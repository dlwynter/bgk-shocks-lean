#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || ( $# -eq 1 && ${1:-} != --cache ) ]]; then
  echo "Usage: bash verify.sh [--cache]" >&2
  exit 2
fi
if [[ ${1:-} == --cache ]]; then
  lake exe cache get
fi
exec bash scripts/check.sh
