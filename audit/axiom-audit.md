# Axiom audit

The pinned checker reported that `OMA.solution` depends only on:

- `propext`
- `Classical.choice`
- `Quot.sound`

Both the wrapper invocation and the explicit-path invocation returned `verdict = accepted`, `errors = []`, and the same axiom set.

The independent dependency walk also checked the proof term transitively and did not find dependence on the official statement placeholder proof. The detailed logs are in:

- `evidence/logs/wrapper-verdict.json`
- `evidence/logs/explicit-verdict.json`
- `evidence/logs/dependency-audit.log`
- `evidence/logs/source-audit.json`

This is an audit of the pinned Lean artifact, not a claim that the three axioms are eliminable.
