"""Experiment 007: for every 4-var f of cost k, best/worst cost drop over the 8 restrictions x_i=b (cost measured in 3-var table).
Sanity theorem: if f has cost k>=1 and depends on a variable, some restriction has cost <= k-1 (a min circuit loses >=1 gate)."""
import json, collections
from algorithms.sat_synth import cost
from algorithms.npn_n4 import transforms, apply, N, M
maps = transforms(); seen = {}; classes = {}
for f in range(1 << N):
    if f in seen: continue
    orb = set()
    for m in maps:
        g = apply(f, m); orb.add(g); orb.add(g ^ M)
    rep = min(orb)
    for g in orb: seen[g] = rep
    classes[rep] = orb
repcost = {int(k, 16): v for k, v in json.load(open("data/npn4_costs.json")).items()}
c4 = {}
for rep, orb in classes.items():
    if repcost[rep] >= 2:
        for g in orb: c4[g] = repcost[rep]
    else:
        for g in orb: c4[g] = cost(g, 4)
c3 = {int(k): v for k, v in json.load(open("data/min_circuit_n3.json")).items()}
def restrict(f, i, b):  # 4-var -> 3-var truth table
    g = 0; pos = 0
    for t in range(16):
        if ((t >> i) & 1) == b:
            g |= ((f >> t) & 1) << pos; pos += 1
    return g
best = collections.Counter(); viol = 0; ex = {}
for f, k in c4.items():
    if k < 2: continue
    drops = [k - c3[restrict(f, i, b)] for i in range(4) for b in (0, 1)]
    best[(k, max(drops))] += 1
    if max(drops) < 1: viol += 1
    if max(drops) < 2 and k not in ex: ex[k] = hex(f)
print("sanity: functions with cost>=2 having NO restriction that drops >=1 gate:", viol)
for k in sorted({a for a, _ in best}):
    tot = sum(v for (a, _), v in best.items() if a == k)
    print(f"cost {k}: total {tot}; best-drop distribution", {d: v for (a, d), v in sorted(best.items()) if a == k})
print("examples where best drop <2:", ex)
