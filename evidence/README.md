# Evidence index

`logs/` contains the exact local checker receipts, build/audit logs, frozen hashes, and upstream-state snapshots used in the independent review.

`finite-checks/` contains the independent exact F3 verification program and its recorded results.

`certificates/` contains the dependency graph, modular Lean source files, and audit scripts used to inspect the proof architecture.

`checker-snapshot/` is the pinned Left to Solve checker/data snapshot used by the review replay. It is preserved for reproducibility and is not presented as original work of this repository.

`source-packages/` contains the original generated evidence bundles from which this standalone repository was assembled.
