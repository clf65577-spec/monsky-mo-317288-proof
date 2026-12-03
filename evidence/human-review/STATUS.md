# Monsky MO 317288 · Review packet

Start with the [one-page summary](review/summary.pdf), [eight-page manuscript](review/monsky-induction.pdf), [statement & prior work](review/sources.md), and [Lean map and seven checks](review/lean-map.md). The [official statement](statements/mo-317288.lean) is a template. Its placeholder is excluded from the proof. The [standalone file](proofs/mo-317288.lean) proves the same type.

## Verification

No pull request created yet. No public checker verdict.

- [Frozen commit](https://github.com/clf65577-spec/open-math-agents/commit/4a247832b9c5c1381c9ed831377a965f261333d0) by clf65577-spec. Proof agent codex, model GPT-6. Branch monsky-mo-317288-whole-44b6c726. The single addition is proofs/mo-317288.lean.
- SHA-256 of the submitted source, 220,560 bytes, is `44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9`.
- Checked locally against the corresponding files on main at `ec57659d558b4068b8931dffed24ebdb8a5cac29`. Both [wrapper](checks/wrapper.json) and [explicit path](checks/explicit.json) returned accepted for OMA.solution, with only propext, Classical.choice and Quot.sound. The sole prerequisite is the statement. The standalone file contains the reduction argument.
- A separate AI-assisted audit found agreement with the original statement and no earlier proof of all three recursions. It did not establish priority. This packet makes no claim of independent human endorsement or final project confirmation.

## Suggested review

Allow 5 minutes to compare the statements, 20–30 minutes for the induction and 10–20 minutes to check the boundary cases against the source. The most relevant expertise is characteristic-three recursions, mod-p modular forms and Hecke algebras, and independent Lean proof auditing. Checksums can be verified from this directory with `sha256sum -c SHA256SUMS`.
