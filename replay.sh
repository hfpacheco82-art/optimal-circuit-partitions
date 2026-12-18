#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
source ./ambiente.sh
export LEAN_PATH="$PWD/objects${TIR3_OFFICIAL_OVERLAY:+:$TIR3_OFFICIAL_OVERLAY}:$TIR3_BASE_LEAN_PATH"
python3 ./replay.py "${1:-3}"
