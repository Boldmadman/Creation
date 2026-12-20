#!/usr/bin/env bash
set -euo pipefail
lean --version
lean T0pi/Tri.lean
python3 scripts/tri_run.py > /tmp/tri_run_now.json
diff /tmp/tri_run_now.json data/tri_run_out.json
echo "VERIFY OK: theorems compile, brute force replay matches archive."
