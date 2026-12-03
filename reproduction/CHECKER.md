# Checker reproduction

Two independent local invocations of the pinned Left to Solve checker accepted the standalone proof.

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

The complete receipts are in `evidence/logs/`.

## Full replay

With a cached FormalConjectures checkout at the pinned commit and its dependencies already installed:

```bash
bash reproduction/replay-checks.sh /absolute/path/to/formal-conjectures /absolute/path/to/new-output
```

The replay script verifies repository hashes, reconstructs the checker layout, runs the wrapper and explicit checker, compiles the standalone proof, performs statement/dependency/source audits, and reruns the independent finite calculation.

## Minimal proof check

In a compatible Left to Solve checkout, place `proofs/mo-317288.lean` at the official proof path, set `OMA_FC` to the pinned FormalConjectures checkout, and run:

```bash
sha256sum proofs/mo-317288.lean
export OMA_FC=/absolute/path/to/formal-conjectures
tools/check.sh proofs/mo-317288.lean verdict.json
cat verdict.json
```
