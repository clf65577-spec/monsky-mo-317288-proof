# Monsky’s three minimal-degree identities

## Statement and Lean target

The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/bb69dbd0a893b3768c6ae6853eed2dfdf7d0c224/statements/mo-317288.lean) matches the three identities in [Paul Monsky’s MathOverflow question 317288](https://mathoverflow.net/questions/317288) of 10 December 2018. Monsky asks for “the smallest degree of $A(f)$” as $f$ ranges over inputs “of exact degree $k$”. All lower coefficients may vary. For example, $A(t^{10})=t^4$, yet $A(t^{10}-t^7)=0$.

| Item | Correspondence |
|---|---|
| Domain | $V=t\mathbf F_3[t^3]$. `InDomain` requires every exponent in the support to be $1\bmod 3$. The zero polynomial belongs to $V$. A finite exact input degree excludes it. |
| Operator | $A(t)=0$, $A(t^4)=t$, $A(t^7)=t^4$ and $A(t^9 f)=2t^9A(f)+t^3A(t^3 f)$. `Abasis j` implements this recursion on $t^{3j+1}$. Summing against the coefficients extends it linearly to $V$. |
| Minimum | `degSet k` collects the image degrees for inputs in $V$ of degree $k$. For $k\equiv1\pmod3$, $k>0$, the input $t^k$ makes the set nonempty. Its values lie in $\{-\infty\}\cup\mathbf N$ inside `WithBot ℤ`, so its least element exists. `IsLeast` requires both attainment and a lower bound. |
| Boundary | A zero image has degree $\bot=-\infty$. Each `d.map` fixes $\bot$. The post parametrizes three residue classes without a separate quantifier. Their positive representatives correspond to $n\ge0$. At $n=0$, kernel elements of degrees $1,10,28$ are $t$, $t^{10}-t^7$ and $t^{28}+t^{19}-t^{16}+t^{13}$. |

The exact theorem signature in namespace `OMA.S_mo_317288` is

```lean
theorem main : ∀ (n : ℕ) (d : WithBot ℤ), IsLeast (degSet (9 * n + 1)) d →
    IsLeast (degSet (81 * n + 1)) (d.map fun x => 9 * x - 11) ∧
    IsLeast (degSet (81 * n + 10)) (d.map fun x => 9 * x + 7) ∧
    IsLeast (degSet (81 * n + 28)) (d.map fun x => 9 * x + 16)
```

## Closest prior work

The review found neither a proof of all three identities nor a direct deduction from the results below. Whether an earlier argument settles them remains open to expert review.

| Source and location | What it establishes or reports | Relation to the target |
|---|---|---|
| Bellaïche and Khare, [*Level 1 Hecke algebras of modular forms modulo p*](https://doi.org/10.1112/S0010437X1400774X) (2015), [appendix with Medvedovsky](https://people.brandeis.edu/~jbellaic/preprint/Heckealgebra6.pdf), Thm. 24, Cor. 25, Ex. 26, Prop. 31, Lemmas 33–35 | Adapted basis, degrees of monomial images and nilpotence estimates. Example 26 already gives the degree-28 witness above as $m(0,2)$ with $t=\widetilde\Delta$. | The basis shift alone leaves the simultaneous bounds on input and image degree undetermined. |
| Medvedovsky, [*Modular forms modulo 3 of level 1*](https://people.mpim-bonn.mpg.de/medved/Mathwriting/ModFormsMod3.pdf), Props. 1 and 11, Thm. 12 | Grading, the related $T_2$ recursion and explicit families of abelian forms. | Identifies the operator’s setting and special families. |
| Medvedovsky, [2015 dissertation](https://people.mpim-bonn.mpg.de/medved/Mathwriting/MedvedovskyDissertation.pdf), §8.3 and Thm. 8.1, and [*Nilpotence order growth of recursion operators in characteristic p*](https://arxiv.org/abs/1707.09846), Thm. 1 and §5 | Bounds for nilpotence orders and applications to Hecke algebra dimensions. | The identities require exact minima after a single application of the operator. |
| Monsky, [MO 310964](https://mathoverflow.net/questions/310964), 19 September 2018, Level 1, Conjecture 1 | Conjectures the ordered kernel degrees and reports verification for sequence indices $n<54$. | With $F=\Delta\bmod3$ and $f\in V$, the initial values and recursion give $T_2(f(F))=F(Af)(F)$. Kernel degrees detect the $-\infty$ cases. |
| Monsky, [MO 317288](https://mathoverflow.net/questions/317288), 10 December 2018 | Monsky gives the other residue classes and states the three remaining identities. He credits Tim Hickey’s program with checking all three through $n=100$. | The range is Monsky’s report. The review did not locate Hickey’s program or a proof for all $n$ in that post. |
