# Reading and replaying MO 317288

Named declarations are indexed by their first line, counting from 1, in [the standalone proof](../proofs/mo-317288.lean), 5,133 lines. Section numbers refer to the [unchanged manuscript](monsky-induction.pdf). See [STATUS.md](../STATUS.md) for repository checks and the pull request, and [sources.md](sources.md) for the comparison with the original problem.

## Read the last eleven lines first

`OMA.solution` (5131) takes the type of the statement’s `main`. Its proof applies the reduction `OMA.R_mo_317288_R1.main` (892) to `Monsky.Assembly.h1` (5129) and `h2` (5128). The premise about the initial least degree belongs to the statement. Both seed claims are discharged. The only import is the statement module (1). The embedded R1 reduction credits `@clf65577-spec` (5).

`officialSharp` (5123) specializes `allStates` (5086) and `allSharp` (3426) to the matrix of the given operator. The entry at row *i*, column *j* is the coefficient of degree *3i + 1* in `Abasis j` (2305). Check the scaled recurrence (2307), zeros on and below the diagonal (2322), three-block identities (1464, 1549, 2337) and the initial entry at row 0, column 1 (5126). For §3, the manuscript’s kernel *K* is Lean’s `N`. Its radical *A* is called `A` locally and is distinct from the polynomial operator of the same name.

## Seven questions for independent review

| Check | Where to look | What must hold |
|---|---|---|
| 1. Complementary degree bounds (§§3, 6) | `Good` 2240, `Odd` 2268, `Odd.detect` 2631, `pairNext` 4958, `hitNext` 5006, `coverNext` 5020 | Indices are *i* and *i.rev*. At the two cutoffs the pairing equals the product of boundary coefficients for **arbitrary** truncated vectors. A lower degree on either side gives zero. Every listed degree has a monic representative, and the list covers every nonzero kernel vector. |
| 2. Order of induction (§§3–6) | `Common` 2215, `step` 2530, `Odd.nd` 2661, `Even.nd` 2738, `baseOdd` 3575, `nextCommon` 3687, `oddEven` 4175, `evenOdd` 5070, `allStates` 5086 | At size 3 the odd state is explicit. At each step, nondegeneracy at the **old** scale gives the next common kernel. Check the source restrictions on the preimage equations and the retained odd state in `Even` (2721). |
| 3. Cancellation of the two outer terms (§6.1) | `extraG` 3858, `extraH` 3875, `center` 4228, `correction_values` 4519, `correction_equal` 4545, `cross_pair` 4785 | Each correction equals the same boundary product under the preimage and orthogonality conditions. Verify both orders of the cross pairing and how the central and outer terms enter `pairNext`. |
| 4. Terminals 4 and 7 (§§7–8) | `Qlift` 2607, `Odd.gammaGood` 2706, `Odd.goodActive` 3400, `sharpMid` 3300, `sharpTop` 3329 | The high block exchanges arguments. Symmetry of *Q* on the common kernel permits the same complementary test for both the lower bound and the lift. |
| 5. Terminals 2 and 6 (§§7–8) | `Odd.goodRad` 3370, `Even.goodRad` 3378, `sharpBeta` 3253, `AllSharp` 2283, `allSharp` 3426 | For word length ℓ, β acts on the radical at sizes $3 \cdot 9^\ell$ and $9 \cdot 9^\ell$ respectively. The four conjuncts occur in order **2, 6, 4, 7**. Check the reflected row indices against `word_index` (2368) and `seed_sharp` (2416). |
| 6. Exact attainment and lower bound (§§7–8) | `H1` 15, `H2` 21, `Sharp` 2237, `sharp_transport` 2435, `primal_mem` 964, `unavoidable_lower` 1072, `seed_degrees` 1205 | H1 asks for an upper bound. The witness has input degree exactly *3J + 1*, output coefficient at *3I + 1* nonzero and all higher coefficients zero. H2 covers every input, including nonmonic ones. Check the conversion to the seed claims at 1219 and 1228. |
| 7. Zero images and arbitrary higher digits (§8) | `a_tel` 187, `one_step_with` 372, `least_inj` 569, `seeds_extend` 736, `owners` 779, `exceptional` 834, `assemble` 863 | The shift bound extends finite pivots. For words using only 0, 1 and 3, all finite minima already occur at other input degrees. Check actual membership of bottom in the degree set, including the empty word, and preservation of bottom under all three maps. |

The manuscript’s §8 derives shifts with a quotient ring. R1 uses a telescoping identity. The certificate dimension in §9 is an additional manuscript claim outside `OMA.solution`.

## Reproduce the standalone check

Use a prepared Left to Solve checkout with the matching statement and dependencies. Use a copy with an unused proof path and place the standalone file at `proofs/mo-317288.lean`. Set `OMA_FC` to the prepared FormalConjectures checkout. From the Left to Solve root run

```bash
export OMA_FC=/absolute/path/to/formal-conjectures
sha256sum proofs/mo-317288.lean
tools/check.sh proofs/mo-317288.lean verdict.json
cat verdict.json
```

| Input | Version or SHA-256 |
|---|---|
| Lean | 4.33.1 |
| FormalConjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Standalone proof | `44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9` |

Compare the verdict fields with `file = proofs/mo-317288.lean`, `type = proof`, `theorem = OMA.solution`, `target = type_of% @OMA.S_mo_317288.main` and `verdict = accepted`. The axiom report for the submitted theorem should list only `propext`, `Classical.choice` and `Quot.sound`.
