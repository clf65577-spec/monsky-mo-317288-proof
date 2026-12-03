#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "$0")/.." && pwd)"
fixture="$repo_root/reproduction/checker-fixture"

if [[ $# != 2 ]]; then
    printf 'Usage: bash reproduction/replay-checks.sh CACHED_FORMAL_CONJECTURES NEW_OUTPUT_DIRECTORY\n' >&2
    exit 2
fi

cached_fc="$(cd "$1" && pwd)"
mkdir -- "$2"
output="$(cd "$2" && pwd)"
expected_fc=9097e2f90e66d2f6244209cb1c07f7120d17ec53
expected_mathlib=0df444a360eaa60ab8c11dca51a86af692955474
proof_sha=44b6c726a6ab5a1d1941e18648b7302dc78d603af43e9b912b157db23ed2ced9

[[ "$(git -C "$cached_fc" rev-parse HEAD)" == "$expected_fc" ]]
[[ "$(git -C "$cached_fc/.lake/packages/mathlib" rev-parse HEAD)" == "$expected_mathlib" ]]

printf '%s  %s\n' "$proof_sha" "$repo_root/proofs/mo-317288.lean" | sha256sum -c

lean_bin="$(cd "$cached_fc" && elan which lean)"
export PATH="$(dirname "$lean_bin"):$PATH"
lean --version | tee "$output/lean-version.txt"
unset LEAN_PATH OMA_CHECK OMA_FC_TEMPLATE OMA_CHECK_GIT_SOURCE OMA_FC_SHARED_SOURCES

git -c core.hooksPath=/dev/null clone --shared --no-checkout "$cached_fc" "$output/formal-conjectures"
export OMA_FC="$output/formal-conjectures"
git -C "$OMA_FC" -c core.hooksPath=/dev/null checkout --detach "$expected_fc"
mkdir -p "$OMA_FC/.lake"
ln -s "$cached_fc/.lake/packages" "$OMA_FC/.lake/packages"

cp -r "$fixture" "$output/oma"
cd "$output/oma"
git init --initial-branch=review/monsky-mo-317288 >/dev/null
git -c core.hooksPath=/dev/null add -- statements/mo-317288.lean
mkdir -p proofs
cp "$repo_root/proofs/mo-317288.lean" proofs/
chmod +x tools/check.sh tools/oma.sh
printf '%s  %s\n' "$proof_sha" proofs/mo-317288.lean | sha256sum -c
python3 -I tools/lint.py proofs/mo-317288.lean data/catalog.json > "$output/lint.json"
tools/oma.sh check mo-317288 2>&1 | tee "$output/wrapper.log"
cp .oma/verdict.json "$output/wrapper-verdict.json"
tools/check.sh proofs/mo-317288.lean "$output/explicit-verdict.json"

cp proofs/mo-317288.lean "$OMA_FC/ReviewProof.lean"
cp "$repo_root/evidence/certificates/ReviewStatement.lean" "$OMA_FC/ReviewStatement.lean"
cp "$repo_root/evidence/certificates/ReviewDependencies.lean" "$OMA_FC/ReviewDependencies.lean"
cd "$OMA_FC"
lake env lean -o .lake/build/lib/lean/ReviewProof.olean ReviewProof.lean > "$output/single-file.log" 2>&1
lake env lean ReviewStatement.lean > "$output/statement-audit.log" 2>&1
lake env lean ReviewDependencies.lean > "$output/dependency-audit.log" 2>&1
printf '%s  %s\n' "$proof_sha" ReviewProof.lean | sha256sum -c
python3 "$repo_root/evidence/certificates/audit_source.py" ReviewProof.lean > "$output/source-audit.json"
python3 "$repo_root/evidence/finite-checks/verify_f3.py" --n 728 --length 3 --out "$output" | tee "$output/finite.log"

printf '\nReplay completed. Compare generated receipts with evidence/logs/.\n'
