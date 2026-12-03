#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
  echo "Usage: bash reproduction/reproduce.sh CACHED_FORMAL_CONJECTURES NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
exec bash "$(cd "$(dirname "$0")" && pwd)/replay-checks.sh" "$1" "$2"
