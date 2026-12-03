# Checker reproduction

Two independent local invocations of the pinned Left to Solve checker accepted the standalone proof in the independent review.

Expected fields:

```json
{
  "file": "proofs/mo-317288.lean",
  "type": "proof",
  "problem": "mo-317288",
  "ok": true,
  "theorem": "OMA.solution",
  "errors": [],
  "target": "type_of% @OMA.S_mo_317288.main",
  "prerequisite": "statements/mo-317288.lean",
  "verdict": "accepted",
  "reason": "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
}
```

The original receipts are in [`../evidence/logs/`](../evidence/logs/).

## Full replay

The repository includes a **minimal checker fixture** at `reproduction/checker-fixture/`. It contains the pinned checker scripts plus only the catalog/data entries needed to identify `mo-317288`; the full historical Left to Solve catalog snapshot is intentionally not duplicated in Git.

With a cached FormalConjectures checkout at the pinned commit and its Mathlib dependencies already installed:

```bash
bash reproduction/replay-checks.sh \
  /absolute/path/to/formal-conjectures \
  /absolute/path/to/new-output
```

The script:

1. verifies the pinned FormalConjectures and Mathlib commits;
2. verifies the golden proof SHA-256;
3. reconstructs the minimal checker layout;
4. runs the wrapper and explicit checker;
5. compiles the standalone proof;
6. reruns the statement/dependency/source audits; and
7. reruns the independent finite calculation.

The replay requires local Lean/Elan, Git, Python 3, and the cached FormalConjectures checkout. It does not download dependencies.

## Minimal proof check in an upstream checkout

In a compatible Left to Solve checkout, place `proofs/mo-317288.lean` at the official proof path, set `OMA_FC` to the pinned FormalConjectures checkout, and run:

```bash
sha256sum proofs/mo-317288.lean
export OMA_FC=/absolute/path/to/formal-conjectures
tools/check.sh proofs/mo-317288.lean verdict.json
cat verdict.json
```

The repository records what was accepted in the independent local review; it does not claim that the upstream Left to Solve project has yet merged or endorsed the proof.
