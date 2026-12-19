"""Independent exact checker; Python 3.9+, standard library only."""
from collections import Counter, deque
from math import isqrt
from fractions import Fraction

N, S, A, B = 49, 100_000, 1009, 10_000

def spider(k):
    e = {(0,i) for i in range(1,k+1)}
    e |= {(i,i+k) for i in range(1,N-k)}
    return e

def neighbors(e):
    ns = [set() for _ in range(N)]
    assert len(e) == N-1
    for i,j in e:
        assert 0 <= i < j < N
        ns[i].add(j); ns[j].add(i)
    q = deque([0])
    seen = {0}
    while q:
        for j in ns[q.popleft()] - seen:
            seen.add(j); q.append(j)
    assert len(seen) == N
    return ns

def qx(ns,x):
    return [len(row)*x[i] + sum(x[j] for j in row) for i,row in enumerate(ns)]

def data(e,upper):
    ns = neighbors(e)
    d = list(map(len,ns))
    def floor_weight(i,j):
        a,b = d[i],d[j]
        rad = S*S*(a**4+b**4)
        z = isqrt(rad)//(a*b)
        assert (z*a*b)**2 <= rad < ((z+1)*a*b)**2
        return z
    h = 2*sum(floor_weight(i,j) + int(upper) for i,j in e)
    x = [1]*N
    for _ in range(7):
        x = qx(ns,x)
    assert min(x) > 0
    return h,x,qx(ns,x),d

def main():
    weakest = None
    for k in range(2,N):
        edges = spider(k)
        lengths = [len(range(i,N,k)) for i in range(1,k+1)]
        assert min(lengths)>0 and max(lengths)-min(lengths)<=1 and sum(lengths)==N-1
        h,x,y,_ = data(edges,False)
        margins = [A*h*u-2*B*S*v for u,v in zip(x,y)]
        assert min(margins)>0, (k,margins)
        bound = max(Fraction(2*S*v,h*u) for u,v in zip(x,y))
        if weakest is None or bound > weakest[0]:
            weakest = (bound,k,min(margins))
    t = spider(11)
    t.remove((34,45)); t.add((1,45))
    h,x,y,d = data(t,True)
    mass = sum(u*u for u in x)
    en = sum(u*v for u,v in zip(x,y))
    margin = 2*B*S*en-A*h*mass
    assert margin>0
    print('order, undirected edges, degree histogram:', N,len(t),sorted(Counter(d).items()))
    z,k,m = weakest
    print('47 candidates: largest rational upper ratio, k, min integer gap:',z,k,m)
    print('witness: H_U, mass, energy, exact integer gap:', h,mass,en,margin)
    print('witness: rational lower ratio:',Fraction(2*S*en,h*mass))
    print('strict rational cut verified: 1009/10000')

if __name__ == '__main__':
    main()
