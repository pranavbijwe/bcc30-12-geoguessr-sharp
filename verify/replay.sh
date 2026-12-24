#!/usr/bin/env bash
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

echo "=== 1. Lean 4 pure-kernel check (lean/GeoguessrSharp.lean) ==="
if command -v lean >/dev/null 2>&1; then
  lean --version
  lean lean/GeoguessrSharp.lean
  echo "Lean 4 check PASSED."
else
  echo "WARNING: 'lean' not found in PATH; skipping Lean kernel check."
fi

echo "=== 2. Exact symbolic algebra + 100-digit Apollonius + Red-Beam tests ==="
python3 verify/verify_bcc30_12.py
echo "Replay PASSED."
