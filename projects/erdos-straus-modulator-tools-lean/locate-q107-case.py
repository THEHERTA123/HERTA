import sympy as sp
from counterexample_search import solution_for_x
import time
bound=20_000_000
qs=list(range(3,104,4))
start=time.time(); checked=0; misses=[]
for p in sp.primerange(2,bound+1):
    if p%24!=1: continue
    checked+=1
    found=None
    for q in qs:
        if q>=p: break
        if solution_for_x(p,(p+q)//4) is not None:
            found=q; break
    if found is None: misses.append(p)
print('checked_primes=',checked)
print('misses_before_q107=',misses)
for p in misses:
    q=107; k=(p+q)//4; sol=solution_for_x(p,k)
    print('q107_check=',(p,q,k,sol))
print('elapsed_seconds=',round(time.time()-start,3))
