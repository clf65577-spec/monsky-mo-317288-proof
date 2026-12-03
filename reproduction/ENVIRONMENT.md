# Pinned environment

The independent replay used the following fixed environment:

- Lean: `4.33.1`
- Lean compiler commit: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
- FormalConjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`
- Left to Solve checker/data snapshot: `430e492d1fe388c2d9d4b291786bfd428e786a35`
- Golden proof SHA-256: `44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9`
- Official statement SHA-256 in this packet: `958ac73b36ef0548901036f65eb8abbed52f27c5ea712fadd7030d9a7167d052`

The exact `lean-toolchain` and `lake-manifest.json` captured during review are stored next to this document.

The replay script assumes the pinned FormalConjectures checkout and its Mathlib package are already cached. It intentionally does not download or mutate remote repositories during verification.
