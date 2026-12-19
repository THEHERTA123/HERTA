"""Separate integer cross-check; not an input to the Lean proof."""
def first_product(limit):
    divisors = [[] for _ in range(limit+1)]
    for u in range(1, limit+1):
        for p in range(u, limit+1, u):
            divisors[p].append(u)
    for p in range(1, limit+1):
        ds = divisors[p]
        for j, f in enumerate(ds):
            h = p // f
            for g in ds[j+1:]:
                i = p // g
                s = h+i
                e = s-f-g
                if e <= 0:
                    break  # later g grows while p//g decreases
                if p % e:
                    continue
                for a in ds:
                    if a >= s: break
                    c, b = p//a, s-a
                    d = s-c
                    V = (a,b,c,d,e,f,g,h,i)
                    if d > 0 and b*d*e == p and len(set(V)) == 9:
                        return p,s,V

ans = first_product(65520)
assert ans == (65520,546,(126,420,520,26,6,180,360,364,182))
print(ans)
