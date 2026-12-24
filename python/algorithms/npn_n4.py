"""Min B2-circuit size for all 65536 4-var functions via NPN-class representatives + SAT synthesis."""
import itertools, collections, json, time, sys
from algorithms.sat_synth import cost
n = 4; N = 16; M = (1 << N) - 1

def transforms():
    perms = list(itertools.permutations(range(n)))
    # row map: new row t' -> source row; input perm + input negation
    maps = []
    for p in perms:
        for neg in range(1 << n):
            m = []
            for t in range(N):
                s = 0
                for i in range(n):
                    if ((t >> i) & 1) ^ ((neg >> i) & 1): s |= 1 << p[i]
                m.append(s)
            maps.append(m)
    return maps

def apply(f, m):
    return sum(((f >> m[t]) & 1) << t for t in range(N))

if __name__ == "__main__":
    maps = transforms(); seen = {}; classes = collections.defaultdict(list)
    for f in range(1 << N):
        if f in seen: continue
        orbit = set()
        for m in maps:
            g = apply(f, m); orbit.add(g); orbit.add(g ^ M)
        rep = min(orbit)
        for g in orbit: seen[g] = rep
        classes[rep] = sorted(orbit)
    print("classes:", len(classes), flush=True)
    hist = collections.Counter(); t0 = time.time(); repcost = {}
    for rep in sorted(classes):
        c = cost(rep, n); repcost[rep] = c
        if c is not None and c >= 2:
            hist[c] += len(classes[rep])
        else:
            for g in classes[rep]: hist[cost(g, n)] += 1
        print(f"rep={rep:#06x} size={len(classes[rep])} cost={c} t={time.time()-t0:.0f}s", flush=True)
    print("HIST", dict(sorted(hist.items())), "total", sum(hist.values()))
    json.dump({hex(k): v for k, v in repcost.items()}, open("data/npn4_costs.json", "w"), indent=1)
