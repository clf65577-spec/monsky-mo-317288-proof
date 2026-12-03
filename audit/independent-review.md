**MATHOVERFLOW 317288**  ·  Independent review brief

# Monsky’s three minimum-degree recursions

The standalone Lean proof establishes all three recursions in the pinned statement. The local checker accepted `OMA.solution`. For the pull request, repository checks and merge status, see [STATUS.md](../STATUS.md). The proof and manuscript were prepared with AI assistance.

## What the theorem says

Over $\mathbb F_3$, take inputs in $t\mathbb F_3[t^3]$ of degree exactly $k$. Write $D(k)$ for the least degree of their images under Monsky’s operator $A$, counting a zero image as $-\infty$. Given $n\ge 0$ and a least degree $d=D(9n+1)$, the theorem gives

$$
\begin{aligned}
 D(81n+1)  &= 9d-11,\\
 D(81n+10) &= 9d+7,\\
 D(81n+28) &= 9d+16.
\end{aligned}
$$

Each affine map fixes $-\infty$. The premise is Lean’s `IsLeast`. The two intermediate claims `H1` and `H2` are proved in the file.

## Why the proof works

At each power of three, split the coefficient matrix into three blocks in each direction. Reversing coordinates turns kernel vectors into tests for membership in the image. A pairing $Q$ on the common kernel and a second pairing $\beta$ on its radical detect the first output degree that cannot be cancelled.

The induction tracks both the possible leading degrees and the values of the pairings. With complementary degree bounds, the relevant pairing equals the product of the two boundary coefficients. This gives a lower bound for every input and a matching degree for a constructed input. Four terminal digits suffice. A shift argument handles higher digits, and every possible finite minimum already belongs to a unique input degree. This forces a zero image whenever every base-nine digit of $n$ is 0, 1 or 3.

## Where to start

- [Lean map](lean-map.md) gives seven checks, exact line numbers and replay commands. The most delicate cancellation is in §6.1 of the [manuscript](monsky-induction.pdf), p. 5, and lines 4519–4554 of [the proof](../proofs/mo-317288.lean).
- [Source comparison and prior work](sources.md) address the original question. Kernel acceptance establishes the formal theorem. Independent mathematical review and priority are separate questions.

**Manuscript note.** The original PDF and Markdown are unchanged. Their opening paragraph predates the completed Lean proof. The formal argument for higher digits uses a telescoping identity in place of the quotient-ring calculation in §8. The additional certificate dimension in §9 falls outside the target theorem.
