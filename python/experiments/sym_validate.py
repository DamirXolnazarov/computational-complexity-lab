"""Experiment 008: validate sym-broken encoding on all 222 n=4 reps; time n=5 UNSAT r=6,7,8 vs plain encoding."""
import json, time, multiprocessing as mp
from algorithms.sat_synth import cost, synth
def w(f,n,r,sym,q): q.put(synth(f,n,r,sym))
def timed(f,n,r,sym,lim):
    q=mp.Queue(); p=mp.Process(target=w,args=(f,n,r,sym,q)); t=time.time(); p.start(); p.join(lim)
    if p.is_alive(): p.kill(); p.join(); return None, lim
    return q.get(), round(time.time()-t,2)
if __name__=="__main__":
    ref={int(k,16):v for k,v in json.load(open("data/npn4_costs.json")).items()}
    t=time.time(); bad=[(hex(k),v,cost(k,4,sym=True)) for k,v in ref.items() if cost(k,4,sym=True)!=v]
    print("n=4 reps checked:",len(ref),"mismatches:",bad,"time",round(time.time()-t,1),flush=True)
    f=0x9f767c44
    for r in (6,7,8,9):
        print("n=5 r=%d"%r, "sym:",timed(f,5,r,True,240), flush=True)
