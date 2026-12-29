#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean BGK/AxiomAudit.lean | tee audit.log
python3 scripts/test_audit.py
