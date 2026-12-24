"""Exact minimum circuit size over the full binary basis B2 (all 16 two-input gates), n inputs.
A state = frozenset of truth tables (ints) available so far (inputs + gates built). Level s = all
states reachable with s gates. cost(f) = first level where f appears. Exhaustive => exact for small n."""
import sys, itertools, json

def inputs(n):
    N = 1 << n; mask = (1 << N) - 1
    ts = [sum(1 << x for x in range(N) if (x >> i) & 1) for i in range(n)]
    return ts, mask

def apply(op, a, b, mask):
    # op: 4-bit truth table of the gate over (a,b): bit (2*a+b)
    r = 0
    if op & 1: r |= ~a & ~b
    if op & 2: r |= ~a & b
    if op & 4: r |= a & ~b
    if op & 8: r |= a & b
    return r & mask

def min_sizes(n, max_gates):
    ts, mask = inputs(n)
    cost = {0: 0, mask: 0}  # constants cost 0 (free); inputs and negations handled by B2 gates
    for t in ts: cost[t] = 0
    # normalize: functions f and ~f have equal cost in B2 (flip last gate), track both
    level = {frozenset(ts)}
    for s in range(1, max_gates + 1):
        nxt = set()
        for st in level:
            L = sorted(st)
            for a, b in itertools.combinations(L, 2):
                for op in range(16):
                    r = apply(op, a, b, mask)
                    if r not in st:
                        nxt.add(st | {r})
                        if r not in cost: cost[r] = s
        level = nxt
        print(f"n={n} gates={s}: states={len(level)} functions_found={len(cost)}/{1 << (1 << n)}", flush=True)
        if len(cost) == 1 << (1 << n): break
    return cost

if __name__ == "__main__":
    n = int(sys.argv[1]); g = int(sys.argv[2])
    c = min_sizes(n, g)
    hist = {}
    for v in c.values(): hist[v] = hist.get(v, 0) + 1
    print("size histogram:", dict(sorted(hist.items())))
    json.dump({str(k): v for k, v in c.items()}, open(f"data/min_circuit_n{n}.json", "w"))
