#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Dual-engine 256-bit certified verifier (mpmath.iv + flint.arb) ==="
python3 -B verify/verify_eskenazis_fisher.py

echo ""
echo "=== 2. Standalone zero-Mathlib Lean 4.37.1 type-check ==="
if command -v lean >/dev/null 2>&1; then
    lean --version
    lean lean/EskenazisFisherCounterexample.lean
    echo "Lean 4 type-check: PASS (0 errors, 0 warnings)"
else
    echo "ERROR: lean not found in PATH" >&2
    exit 1
fi

echo ""
echo "=== 3. Mechanical strict Lean audit (axioms, warnings, autoImplicit, anti-vacuity) ==="
python3 verify/audit_lean.py lean/EskenazisFisherCounterexample.lean \
    --strict-warnings --require-autoimplicit-false

echo ""
echo "=== REPLAY COMPLETE: ALL CHECKS PASSED ==="
