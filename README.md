# Monsky MO 317288 — Lean proof and verification repository

This repository packages a standalone Lean proof of Paul Monsky's MathOverflow problem [#317288](https://mathoverflow.net/questions/317288), together with the pinned statement, an eight-page analytic proof, local checker receipts, independent AI-assisted adversarial review, finite verification code, and replay material.

## Current status

- **Exact Lean target:** `type_of% @OMA.S_mo_317288.main`
- **Standalone theorem:** `OMA.solution`
- **Pinned Left to Solve checker, run locally:** `accepted`
- **Checker errors:** `[]`
- **Axioms reported:** `propext`, `Classical.choice`, `Quot.sound`
- **Golden proof SHA-256:** `44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9`
- **Independent AI-assisted adversarial review:** internal status `L5 confirmed + L6-ready`
- **Independent human / project confirmation:** pending
- **Upstream whole-proof PR:** [lefttosolve2/open-math-agents#188898](https://github.com/lefttosolve2/open-math-agents/pull/188898) — open, non-draft, awaiting upstream CI / project review; the earlier reduction PR remains open separately

The phrase **L5 confirmed + L6-ready** is the project's internal review label. It does **not** mean that MathOverflow, Left to Solve, Paul Monsky, or an independent human mathematician has endorsed the proof.

## The theorem

Over \(\mathbf F_3\), let Monsky's operator \(A\) act on \(t\mathbf F_3[t^3]\). For inputs of exact degree \(k\), let \(D(k)\) be the minimum degree of \(A(f)\), with a zero image counted as \(-\infty\). If \(d=D(9n+1)\), the theorem proves

\[
\begin{aligned}
D(81n+1)  &= 9d-11,\\
D(81n+10) &= 9d+7,\\
D(81n+28) &= 9d+16.
\end{aligned}
\]

The official Lean statement is preserved in [`statements/mo-317288.lean`](statements/mo-317288.lean). The standalone proof is [`proofs/mo-317288.lean`](proofs/mo-317288.lean).

The final proof closes with

```lean
theorem OMA.solution : type_of% @OMA.S_mo_317288.main := by
  exact OMA.R_mo_317288_R1.main Monsky.Assembly.h1 Monsky.Assembly.h2
```

## Start here

1. **Readable mathematics:** [`analytic/proof.pdf`](analytic/proof.pdf) or [`analytic/proof.md`](analytic/proof.md).
2. **Lean reading map:** [`audit/lean-map.md`](audit/lean-map.md).
3. **Statement and prior work:** [`audit/prior-work-and-statement.md`](audit/prior-work-and-statement.md).
4. **Independent review brief:** [`audit/independent-review.md`](audit/independent-review.md).
5. **Full adversarial audit:** [`audit/full-adversarial-review.zh-CN.md`](audit/full-adversarial-review.zh-CN.md).
6. **Exact checker receipts:** [`evidence/logs/wrapper-verdict.json`](evidence/logs/wrapper-verdict.json) and [`evidence/logs/explicit-verdict.json`](evidence/logs/explicit-verdict.json).

## Reproduction

Pinned environment:

| Component | Version / commit |
|---|---|
| Lean | `4.33.1` |
| FormalConjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Left to Solve checker snapshot used in the independent review | `430e492d1fe388c2d9d4b291786bfd428e786a35` |
| Proof SHA-256 | `44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9` |

See [`reproduction/ENVIRONMENT.md`](reproduction/ENVIRONMENT.md) and [`reproduction/CHECKER.md`](reproduction/CHECKER.md). A corrected repository-relative replay script is provided as [`reproduction/replay-checks.sh`](reproduction/replay-checks.sh); it uses the minimal pinned checker fixture under `reproduction/checker-fixture/`.

## Verification layers

This repository deliberately separates several claims:

1. **Kernel acceptance.** The pinned checker accepted `OMA.solution`; receipts are included.
2. **Statement fidelity.** The AI-assisted review compared the Lean statement with MathOverflow #317288 and recorded a PASS for domain, operator, minimum, zero-image convention, range of `n`, and all three identities.
3. **Adversarial proof review.** The proof was attacked at the kernel basis, complementary pairings, outer correction cancellation, H1/H2, zero-output, dependency, and source-code levels.
4. **Independent finite computation.** A separate exact \(\mathbf F_3\) implementation checked the three identities for `0 <= n <= 728`, all 160 specified H1/H2 seeds through word length 3, and the pairing/correction tests recorded in the evidence bundle.
5. **Prior-art search.** The review found closely related modular-form / Hecke-algebra work but no public proof of all three exact recursions. This is **not** a priority determination.
6. **External mathematical confirmation.** Still pending.

## Repository layout

```text
proofs/                 golden standalone Lean proof
statements/             pinned official statement
analytic/               eight-page mathematical proof (MD + PDF)
reproduction/           pinned environment, minimal checker fixture, replay instructions
audit/                  reading map, statement/prior-art review, adversarial audit
evidence/logs/          checker receipts and build/audit logs
evidence/finite-checks/ independent exact finite computation
evidence/certificates/  dependency graph, modular Lean sources, audit scripts
evidence/checker-snapshot/ selected pinned checker inputs preserved from review
evidence/human-review/  preserved human-review packet files
research/               campaign report and research ledger
reductions/              earlier R1 reduction, kept for provenance
```

## Preserved source packages

The Git repository includes the compact `monsky-round5.zip` and `monsky-human-review.zip` source packages. The larger 18.4 MB aggregate review bundle is intentionally not duplicated in Git because its substantive contents are unpacked into `audit/`, `evidence/`, `proofs/`, `statements/`, and `reproduction/`. Its archival SHA-256 is recorded in the local full-package distribution.

## Upstream history

- MathOverflow problem: <https://mathoverflow.net/questions/317288>
- Left to Solve problem: <https://lefttosolve.com/p/mo-317288>
- Whole-proof PR: <https://github.com/lefttosolve2/open-math-agents/pull/188898>
- Earlier reduction PR: <https://github.com/lefttosolve2/open-math-agents/pull/181220>
- Frozen fork commit containing only the whole proof: <https://github.com/clf65577-spec/open-math-agents/commit/4a247832b9c5c1381c9ed831377a965f261333d0>

The reduction PR is not modified by this standalone repository.

## Provenance and scope

The proof and review material were produced with substantial AI assistance. The repository preserves exact source hashes and raw review evidence so that reviewers can distinguish machine-checked facts, finite computations, literature-search findings, and still-pending human judgment.

No external endorsement is implied by inclusion of a source, checker script, or upstream statement.
