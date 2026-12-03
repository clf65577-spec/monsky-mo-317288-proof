"""Independent, exact F3 checks of the published recurrence and reviewed claims."""

import argparse
import csv
import itertools
import json
from pathlib import Path


ZERO = (0, 0)
REVERSE_BYTE = bytes(int(f"{byte:08b}"[::-1], 2) for byte in range(256))


def add(a, b):
    a1, a2 = a
    b1, b2 = b
    occupied_a = a1 | a2
    occupied_b = b1 | b2
    return (
        (a1 & ~occupied_b) | (b1 & ~occupied_a) | (a2 & b2),
        (a2 & ~occupied_b) | (b2 & ~occupied_a) | (a1 & b1),
    )


def neg(a):
    return a[1], a[0]


def scale(a, scalar):
    return (ZERO, a, neg(a))[scalar % 3]


def degree(a):
    return (a[0] | a[1]).bit_length() - 1


def coeff(a, exponent):
    return ((a[0] >> exponent) & 1) + 2 * ((a[1] >> exponent) & 1)


def monomial(exponent, scalar=1):
    return scale((1 << exponent, 0), scalar)


def shift(a, amount):
    return a[0] << amount, a[1] << amount


def block(a, width, index):
    offset = width * index
    mask = (1 << width) - 1
    return (a[0] >> offset) & mask, (a[1] >> offset) & mask


def pack(a, b, c, p):
    return add(a, add(shift(b, p), shift(c, 2 * p)))


def entries(a):
    for scalar, plane in enumerate(a, start=1):
        while plane:
            bit = plane & -plane
            yield bit.bit_length() - 1, scalar
            plane ^= bit


def combine(vectors, coefficients):
    value = ZERO
    for index, scalar in entries(coefficients):
        value = add(value, scale(vectors[index], scalar))
    return value


def dot(a, b):
    a1, a2 = a
    b1, b2 = b
    return (
        (a1 & b1).bit_count() + (a2 & b2).bit_count()
        - (a1 & b2).bit_count() - (a2 & b1).bit_count()
    ) % 3


def reverse(a, size):
    width = (size + 7) // 8
    pad = 8 * width - size
    return tuple(
        int.from_bytes(x.to_bytes(width, "little").translate(REVERSE_BYTE)[::-1],
                       "little") >> pad
        for x in a
    )


def pair(a, b, size):
    return dot(a, reverse(b, size))


def adjoint(columns):
    size = len(columns)
    result = [[0, 0] for _ in range(size)]
    for j, column in enumerate(columns):
        for i, scalar in entries(column):
            result[size - 1 - i][scalar - 1] |= 1 << (size - 1 - j)
    return [tuple(column) for column in result]


def original_columns(limit):
    # A(t*t^(3*j)) = t*B_j(t^3); shifts by 3 and 9 in t become 1 and 3.
    columns = [ZERO, monomial(0), monomial(1)]
    for j in range(3, limit + 1):
        columns.append(add(shift(columns[j - 2], 1), neg(shift(columns[j - 3], 3))))
    assert all(degree(b) < j for j, b in enumerate(columns))
    return columns


def literal_source_check(columns, limit=120):
    # Separate sparse calculation in the original t exponents, with 2 as a scalar.
    literal = [{}, {1: 1}, {4: 1}]
    for j in range(3, limit + 1):
        target = {}
        for source, scalar, offset in [(literal[j - 3], 2, 9), (literal[j - 2], 1, 3)]:
            for k, a in source.items():
                target[k + offset] = (target.get(k + offset, 0) + scalar * a) % 3
        literal.append({k: a for k, a in target.items() if a})
    for j in range(limit + 1):
        assert literal[j] == {3 * k + 1: a for k, a in entries(columns[j])}, j
    return literal


class Echelon:
    """Descending-row column elimination, tracking the input for each operation."""

    def __init__(self, columns, keep=(), check_at=None):
        self.pivots = {}
        self.kernel = []
        self.minimum = []
        self.witnesses = {}
        for owner, column in enumerate(columns):
            reduced, adjustment = self.reduce(column)
            witness = add(monomial(owner), adjustment)
            row = degree(reduced)
            self.minimum.append(row)
            if check_at is not None:
                check_at(owner, row)
            if row == -1:
                self.kernel.append(witness)
            else:
                inv = coeff(reduced, row)  # Each nonzero scalar is its own inverse.
                self.pivots[row] = (scale(reduced, inv), scale(witness, inv), owner)
            if owner in keep:
                self.witnesses[owner] = (reduced, witness)

    def reduce(self, value):
        adjustment = ZERO
        while value != ZERO:
            row = degree(value)
            if row not in self.pivots:
                break
            pivot, lift, _ = self.pivots[row]
            minus = -coeff(value, row)
            value = add(value, scale(pivot, minus))
            adjustment = add(adjustment, scale(lift, minus))
        return value, adjustment

    def solve(self, value):
        residual, adjustment = self.reduce(value)
        assert residual == ZERO, f"no solution, residual starts at {degree(residual)}"
        return neg(adjustment)

    def dual(self, row, owner, reduced):
        # Specify the value on the new image, then solve all earlier constraints.
        certificate = monomial(row, coeff(reduced, row))
        for lead in range(row + 1, owner):
            if lead in self.pivots:
                pivot, _, earlier = self.pivots[lead]
                if earlier < owner:
                    certificate = add(certificate, monomial(lead, -dot(certificate, pivot)))
        return certificate


class Window:
    def __init__(self, columns, p):
        self.p = p
        self.b = columns[:p]
        self.u = [block(col, p, 0) for col in columns[p:2 * p]]
        self.d = [block(col, p, 1) for col in columns[p:2 * p]]
        self.e = adjoint(self.b)
        self.w = adjoint(self.u)
        assert self.d == adjoint(self.d), ("D adjoint", p)
        for j in range(p):
            assert columns[p + j] == pack(self.u[j], self.d[j], ZERO, p), ("S1", p, j)
            assert columns[2*p + j] == pack(ZERO, add(self.b[j], self.w[j]), self.e[j], p), (
                "S2", p, j)
        self.b_elim = Echelon(self.b)
        self.d_elim = Echelon(self.d)
        self.kernel = self.b_elim.kernel
        assert self.kernel == self.d_elim.kernel == Echelon(self.e).kernel, ("kernel", p)
        self.q_matrix = [
            self.q_against_kernel(self.mv(self.u, vector)) for vector in self.kernel
        ]
        for i, col in enumerate(self.q_matrix):
            for j, other in enumerate(self.q_matrix):
                assert coeff(col, j) == coeff(other, i), ("Q symmetry", p, i, j)
        self.q_elim = Echelon(self.q_matrix)
        self.radical = [combine(self.kernel, v) for v in self.q_elim.kernel]

    def mv(self, matrix, vector):
        return combine(matrix, vector)

    def pair(self, a, b):
        return pair(a, b, self.p)

    def q_against_kernel(self, image):
        coordinates = ZERO
        reverse_image = reverse(image, self.p)
        for j, k in enumerate(self.kernel):
            coordinates = add(coordinates, monomial(j, dot(reverse_image, k)))
        return coordinates

    def q(self, a, b):
        return self.pair(self.mv(self.u, a), b)

    def delta_op(self, a):
        return add(self.mv(self.w, a), neg(self.mv(self.u, a)))

    def preimages(self, vector):
        v = self.mv(self.u, vector)
        w = self.mv(self.w, vector)
        return (
            self.b_elim.solve(v), self.b_elim.solve(w),
            self.d_elim.solve(v), self.d_elim.solve(w),
        )

    def orthogonal_lift(self, low_vector):
        rhs = self.delta_op(low_vector)
        initial = self.d_elim.solve(rhs)
        q_initial = self.q_against_kernel(self.mv(self.u, initial))
        correction = combine(self.kernel, self.q_elim.solve(neg(q_initial)))
        lift = add(initial, correction)
        assert self.mv(self.d, lift) == rhs
        assert self.q_against_kernel(self.mv(self.u, lift)) == ZERO
        return lift


def verify_transition(old, new):
    p = old.p
    assert new.p == 3*p
    for j, (b, u, d, e, w) in enumerate(zip(old.b, old.u, old.d, old.e, old.w)):
        assert tuple(new.b[j + b_ix*p] for b_ix in range(3)) == (
            b, pack(u, d, ZERO, p), pack(ZERO, add(b, w), e, p)
        ), ("B block transfer", p, j)
        assert tuple(new.u[j + b_ix*p] for b_ix in range(3)) == (
            pack(ZERO, u, d, p), pack(ZERO, ZERO, add(b, w), p), pack(ZERO, ZERO, u, p)
        ), ("U block transfer", p, j)
        assert tuple(new.d[j + b_ix*p] for b_ix in range(3)) == (
            neg(b), pack(add(e, neg(u)), neg(d), ZERO, p), pack(d, add(b, neg(w)), neg(e), p)
        ), ("D block transfer", p, j)
    lifts = [
        pack(neg(old.b_elim.solve(old.mv(old.u, vector))), vector, ZERO, p)
        for vector in old.radical
    ]
    assert len(new.kernel) == len(old.kernel) + len(lifts)
    assert all(combine(new.b, x) == ZERO for x in old.kernel + lifts), ("lift", p)
    assert sorted(map(degree, new.kernel)) == sorted(map(degree, old.kernel + lifts)), (
        "full kernel degrees", p)


def numbers(length):
    return sorted(
        sum(s * 9**k for k, s in enumerate(word))
        for word in itertools.product((0, 1, 3), repeat=length)
    )


def triad(w, x, y, pre_x):
    _, _, t, z = pre_x
    vy, wy = w.mv(w.u, y), w.mv(w.w, y)
    return w.pair(z, wy), w.pair(t, wy), w.pair(t, vy)


def verify_windows(columns, max_length):
    records = []
    previous = Window(columns, 1)
    for length in range(max_length + 1):
        r = 9**length
        offsets = [3 * v for v in numbers(length)]
        odd, even = Window(columns, 3*r), Window(columns, 9*r)
        verify_transition(previous, odd)
        verify_transition(odd, even)
        previous = even
        m = len(offsets)
        p = odd.p
        assert list(map(degree, odd.kernel)) == offsets
        assert odd.radical == odd.kernel
        assert list(map(degree, even.kernel)) == offsets + [p + k for k in offsets]
        assert list(map(degree, even.radical)) == offsets
        pre_odd = [odd.preimages(x) for x in odd.kernel]
        pre_even = [even.preimages(x) for x in even.radical]
        corrections = [even.orthogonal_lift(x) for x in odd.kernel]
        x_even = [lift[0] for lift in pre_even]
        u_corrections = [even.mv(even.u, x) for x in corrections]
        delta_corrections = [even.delta_op(x) for x in corrections]
        ell = [
            add(odd.mv(odd.d, pre[0]), neg(add(odd.mv(odd.b, pre[0]), odd.mv(odd.e, pre[0]))))
            for pre in pre_odd
        ]
        # A degree-ordered monic basis spans each allowed cutoff by its prefix.
        # Testing this weak anti-triangle thus tests all pairs of vectors in each
        # complementary cutoff, with leading coefficients also allowed to vanish.
        for i in range(m):
            for j in range(m - i):
                edge = int(i + j == m - 1)
                label = (length, i, j)
                a, b = odd.kernel[i], odd.kernel[j]
                assert triad(odd, a, b, pre_odd[i]) == (edge, -edge % 3, 0), ("odd", label)
                assert triad(even, even.radical[i], even.radical[j], pre_even[i]) == (edge,)*3, (
                    "even", label)
                assert even.q(even.kernel[m+i], even.kernel[m+j]) == edge, ("Q4", label)
                assert even.q(even.kernel[m+j], even.kernel[m+i]) == edge, ("Q7", label)
                assert ell[i] == ZERO or ell[j] == ZERO, ("L", label)
                for left in pre_odd[i]:
                    for right in pre_odd[j]:
                        d_right = odd.mv(odd.d, right)
                        assert odd.pair(left, add(odd.mv(odd.b, right), d_right)) == 0, (
                            "supp B+D", label)
                        assert odd.pair(left, add(odd.mv(odd.e, right), d_right)) == 0, (
                            "supp E+D", label)
                c1 = even.pair(delta_corrections[i], x_even[j])
                c2 = even.pair(u_corrections[i], corrections[j])
                assert (c1, c2) == (edge, edge), ("outer corrections", label, c1, c2)
        # Check independence from the chosen representative: homogeneous
        # differences in b are radical vectors and those in X are kernel vectors.
        for delta_a in delta_corrections:
            assert all(even.pair(delta_a, k) == 0 for k in even.kernel), ("X coset", length)
        for a in even.radical:
            delta_a, ua = even.delta_op(a), even.mv(even.u, a)
            assert all(even.pair(delta_a, x) == 0 for x in x_even), ("b coset 1", length)
            assert all(even.pair(ua, b) == 0 for b in corrections), ("b coset 2L", length)
            assert all(even.pair(ux, a) == 0 for ux in u_corrections), ("b coset 2R", length)
            assert all(even.pair(delta_a, k) == 0 for k in even.kernel), ("joint coset", length)
            assert all(even.pair(ua, other) == 0 for other in even.radical), (
                "both b cosets", length)
        for pre_x in pre_even:
            for pre_y in pre_even:
                for y in pre_y:
                    d_y = even.mv(even.d, y)
                    assert all(even.pair(x, add(even.mv(even.b, y), d_y)) == 0 for x in pre_x)
                    assert all(even.pair(x, add(even.mv(even.e, y), d_y)) == 0 for x in pre_x)
        records.append({
            "length": length, "odd_p": p, "even_p": even.p, "m": m,
            "strict_before": m*(m-1)//2, "boundary": m,
        })
    return records


def seeds(max_length):
    result = []
    for length in range(max_length + 1):
        r = 9**length
        vals = numbers(length)
        for i, word in enumerate(vals):
            complement = vals[-1-i]
            for terminal, factor in [(2, 2), (4, 5), (6, 8), (7, 14)]:
                j = 3 * (terminal*r + word)
                expected = (factor+1)*r - 1 - 3*complement
                result.append((length, word, terminal, j, expected))
    return result


def original_degree(row):
    return None if row < 0 else 3*row + 1


def isolate_special_column(columns, j):
    regular = Echelon([columns[k] for k in range(j) if k % 9 not in (0, 3)])
    residual = columns[j]
    for row, (pivot, _, _) in sorted(regular.pivots.items(), reverse=True):
        residual = add(residual, scale(pivot, -coeff(residual, row)))
    return residual


def run(limit, length, out):
    if limit < 0 or length < 0:
        raise ValueError("limit and word length must be nonnegative")
    cases = seeds(length)
    final = max(27*limit+9, 27 * 9**length-1, 120)
    cols = original_columns(final)
    literal = literal_source_check(cols)
    expected = {j: i for _, _, _, j, i in cases}
    expected[0] = expected[3] = expected[9] = -1
    early = {}

    def stop_on_disagreement(j, row):
        if j in expected:
            assert row == expected[j], ("predicted seed/zero", j, row, expected[j])
        if j % 3 == 0:
            early[j] = original_degree(row)
        n = j // 27
        if j % 27 in (0, 3, 9) and n <= limit:
            d = early[3*n]
            constant = {0: -11, 3: 7, 9: 16}[j % 27]
            claim = None if d is None else 9*d + constant
            assert original_degree(row) == claim, ("MathOverflow", n, constant, row, claim)

    e = Echelon(cols, expected, stop_on_disagreement)
    assert literal[9] == {13: 1}
    assert add(add(cols[9], cols[6]), add(neg(cols[5]), cols[4])) == ZERO
    assert add(cols[3], neg(cols[2])) == ZERO
    special_21, special_36 = (isolate_special_column(cols, j) for j in (21, 36))
    assert degree(special_21) == degree(special_36) == 14
    assert coeff(special_21, 14) == 1 and coeff(special_36, 14) == 2
    assert e.minimum[21] == 14 and e.minimum[36] == -1
    certs = []
    for ell, word, terminal, j, i in cases:
        reduced, witness = e.witnesses[j]
        assert degree(witness) == j and coeff(witness, j) == 1, ("H1 degree", j)
        assert combine(cols, witness) == reduced and degree(reduced) == i, ("H1 image", j)
        dual = e.dual(i, j, reduced)
        assert all(k >= i for k, _ in entries(dual))
        assert all(dot(dual, cols[k]) == 0 for k in range(j)), ("H2 earlier columns", j)
        assert dot(dual, cols[j]) == 1, ("H2 lead", j)
        rank = sum(i <= row < j and owner <= j for row, (_, _, owner) in e.pivots.items())
        affine_dim = j - i - rank
        if terminal in (4, 7):
            assert affine_dim == 3 * 3**ell-1, ("manuscript section 9", j, affine_dim)
        certs.append([ell, word, terminal, j, i, 3*j+1, 3*i+1, affine_dim])
    windows = verify_windows(cols, length)
    out.mkdir(parents=True, exist_ok=True)
    with (out / "seed-checks.csv").open("w", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(["length", "word_value", "terminal", "J", "I", "exponent", "degree", "dual_dim"])
        writer.writerows(certs)
    result = {
        "n_range_inclusive": [0, limit],
        "original_formula_equalities": 3*(limit+1),
        "literal_original_columns_cross_checked": len(literal),
        "largest_basis_column_J": final,
        "zero_dmin": {str(k): original_degree(e.minimum[(k-1)//3]) for k in (1, 10, 28)},
        "seed_H1_and_H2_instances": len(cases),
        "paired_cutoffs_and_outer_corrections": windows,
        "regular_only_residuals_at_21_36": {
            "21": sorted(entries(special_21)), "36": sorted(entries(special_36)),
        },
        "cancellation_windows_J": {
            str(j): e.minimum[j] for j in range(17, 41) if abs(j-21) <= 4 or abs(j-36) <= 4
        },
    }
    (out / "finite-results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, default=728)
    parser.add_argument("--length", type=int, default=3)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    run(args.n, args.length, args.out)
