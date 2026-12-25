#!/usr/bin/env bash
# Reproduce the core experiments sequentially (so timings are not distorted by parallel jobs).
# Usage: scripts/audit_run.sh  (from repo root). Logs go to data/audit/. Total runtime ~25-30 min on an M4.
set -u
cd "$(dirname "$0")/.."
export PYTHONPATH=python
OUT=data/audit; mkdir -p "$OUT"
TIMEFORMAT='wall=%Rs user=%Us sys=%Ss'
run () { name="$1"; shift; echo "== $name: $*" | tee -a "$OUT/summary.txt"; { time "$@" > "$OUT/$name.log" 2>&1; } 2>> "$OUT/summary.txt"; echo "   exit=$?" >> "$OUT/summary.txt"; }
: > "$OUT/summary.txt"
run A_phase_transition_n60   uv run python -m experiments.phase_transition 60
run B_pigeonhole_cdcl_n10    uv run python -m experiments.pigeonhole 10
run C_min_circuit_bfs_n2     uv run python python/algorithms/min_circuit.py 2 6
run C_min_circuit_bfs_n3     uv run python python/algorithms/min_circuit.py 3 6
run C_sat_synth_plain_n3     uv run python python/algorithms/sat_synth.py 3
run C_npn_n4_all_65536       uv run python -m algorithms.npn_n4
run E_lp_pigeonhole          uv run python -m experiments.side_a_lp
run E_nullstellensatz        uv run python -m experiments.side_b_nullstellensatz
run C_symmetric_4var         uv run python -m experiments.side_c_symmetric
run D_min_resolution_php1    uv run python -m algorithms.min_resolution 1
run D_min_resolution_php2    uv run python -m algorithms.min_resolution 2
echo "DONE" >> "$OUT/summary.txt"
