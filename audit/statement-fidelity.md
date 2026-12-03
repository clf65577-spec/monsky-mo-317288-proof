# Statement fidelity

The independent AI-assisted review compared the pinned Lean statement with Paul Monsky's MathOverflow #317288 and recorded PASS on the following points:

1. **Domain:** coefficients are in `ZMod 3`; nonzero monomials have exponents congruent to 1 modulo 3; the zero polynomial is allowed in the domain but excluded from a finite exact-degree class.
2. **Operator `A`:** the three initial values and the characteristic-3 recursion agree with the source formulation; the Lean basis recursion extends linearly to all domain polynomials.
3. **Minimum:** `degSet` plus `IsLeast` encodes the least output degree among exact-degree inputs.
4. **Zero images:** bottom in `WithBot ℤ` represents degree negative infinity and is preserved by all three affine maps.
5. **Parameter range:** the Lean theorem quantifies `n : ℕ`, including the `n = 0` boundary case.
6. **Three identities:** the left arguments are `81n+1`, `81n+10`, `81n+28`, all using `D(9n+1)` with constants `-11`, `+7`, `+16` after multiplication by 9.

The full source-by-source discussion is in `audit/prior-work-and-statement.md` and `audit/full-adversarial-review.zh-CN.md`.
