"""Independent checker 1+2 (Exp audit): (1) extract the circuit from the SAT model and SIMULATE it (upper-bound side
verified without trusting the encoding); (2) recompute costs of random 4-var functions DIRECTLY (no NPN-class shortcut)
and compare with the class table data/npn4_costs.json (validates the class reduction).
Seeds: 2026. Usage: PYTHONPATH=python uv run python -m experiments.check_circuits [k]"""
import json, random, sys, time
from algorithms.sat_synth import synth, cost
from algorithms.npn_n4 import transforms, apply, N, M

def simulate(gates, n):
    NN = 1 << n
    ins = [sum(1 << t for t in range(NN) if (t >> i) & 1) for i in range(n)]
    vals = list(ins)
    for (j, k, (o01, o10, o11)) in gates:
        a, b = vals[j], vals[k]; r = 0
        mask = (1 << NN) - 1
        if o01: r |= ~a & b
        if o10: r |= a & ~b
        if o11: r |= a & b
        vals.append(r & mask)
    return vals[-1]

if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(2026); n = 4
    maps = transforms()
    def rep_of(f):
        orb = set()
        for m in maps:
            g = apply(f, m); orb.add(g); orb.add(g ^ M)
        return min(orb)
    table = {int(h, 16): v for h, v in json.load(open("data/npn4_costs.json")).items()}
    bad_sim = bad_cls = checked = 0; t0 = time.time()
    for _ in range(k):
        f = rng.getrandbits(1 << n)
        g = f ^ M if f & 1 else f                 # normalised (g(0)=0)
        c = cost(f, n, sym=True)
        if c is not None and c >= 1:
            gates = synth(g, n, c, sym=True, return_circuit=True)
            ok = isinstance(gates, list) and simulate(gates, n) == g
            bad_sim += (not ok)
        tc = table[rep_of(f)]
        # class table is only claimed for cost >= 2 (cost-0/1 are handled per function in npn_n4)
        if tc >= 2:
            bad_cls += (c != tc)
        checked += 1
    print(f"checked={checked} simulation_failures={bad_sim} class_table_mismatches={bad_cls} secs={time.time()-t0:.0f}")
