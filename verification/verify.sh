#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake build
lake env lean verification/Audit.lean
lake env lean --run verification/Inventory.lean
lake env leanchecker --fresh -v Zhu75
python3 verification/check.py
python3 verification/direct_rank.py
