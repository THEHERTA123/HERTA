"""Fast exact audit of q=4*a*t+4*B-1 with D=p^i*K^j.

For a>0, evaluating at the root of q shows that divisibility can occur only
when p(root) is -1 or -4.  The script checks those candidates and verifies
integer polynomial quotients.  The a=0 case is checked coefficientwise.
"""
import argparse
import sympy as sp

parser = argparse.ArgumentParser()
parser.add_argument('--a-max', type=int, default=100)
parser.add_argument('--B-max', type=int, default=400)
args = parser.parse_args()
t = sp.symbols('t')
p = 24*t + 1

def integer_quotient(P, Q):
    Pp = sp.Poly(sp.expand(P), t, domain=sp.QQ)
    Qp = sp.Poly(sp.expand(Q), t, domain=sp.QQ)
    quo, rem = sp.div(Pp, Qp, domain=sp.QQ)
    if not rem.is_zero:
        return None
    if any(c.q != 1 for c in quo.all_coeffs()):
        return None
    return quo.as_expr()

hits = []
checked = 0
for a in range(args.a_max + 1):
    for B in range(1, args.B_max + 1):
        q = 4*a*t + 4*B - 1
        K = (a + 6)*t + B
        for i in range(3):
            for j in range(3):
                checked += 1
                D = p**i * K**j
                E = p**(2-i) * K**(2-j)
                if a == 0:
                    # q is constant, so coefficientwise divisibility is exact.
                    ok = all(int(c) % (4*B-1) == 0 for P in (p*K+D, p*K+E)
                             for c in sp.Poly(sp.expand(P), t, domain=sp.ZZ).all_coeffs())
                    if ok:
                        hits.append((a,B,i,j,q,K))
                    continue
                p0 = sp.Rational(a + 6 - 24*B, a)
                s = i + j
                # Derived necessary and sufficient root-value equation.
                if p0**(s-2) != -sp.Rational(4)**(j-1):
                    continue
                y = integer_quotient(p*K+D, q)
                z = integer_quotient(p*K+E, q)
                if y is not None and z is not None:
                    hits.append((a,B,i,j,sp.factor(q),sp.factor(K),y,z))

print(f'searched_a=0..{args.a_max},B=1..{args.B_max}')
print(f'candidate_pairs_checked={checked}')
print(f'hits={len(hits)}')
for hit in hits[:50]:
    print(hit)
