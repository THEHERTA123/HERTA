import sympy as sp
from counterexample_search import solution_for_x
import time
from collections import Counter
bound=20_000_000
q_bound=107
qs=list(range(3,q_bound+1,4))
start=time.time(); checked=0; misses=[]; selected=[]; first_qs=[]
for p in sp.primerange(2,bound+1):
    if p%24!=1: continue
    checked+=1
    found=None
    for q in qs:
        if q>=p: break
        k=(p+q)//4
        sol=solution_for_x(p,k)
        if sol is not None:
            found=(q,k,sol); first_qs.append(q); break
    if found is None: misses.append(p)
    elif p in (73,97,193,1129,1201,21169): selected.append((p,found))
print('bound=',bound)
print('q_bound=',q_bound)
print('q_count=',len(qs))
print('checked_primes=',checked)
print('misses=',misses[:20], 'miss_count=',len(misses))
print('selected=',selected)
print('max_minimal_q=',max(first_qs) if first_qs else None)
print('minimal_q_histogram=',sorted(Counter(first_qs).items()))
print('elapsed_seconds=',round(time.time()-start,3))

