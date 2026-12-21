import sympy as sp
import argparse

parser = argparse.ArgumentParser()
parser.add_argument('--c-max', type=int, default=30)
parser.add_argument('--d-max', type=int, default=120)
args = parser.parse_args()

t = sp.symbols('t', integer=True, nonnegative=True)
p = 24*t + 1

def integer_polynomial_quotient(P, Q):
    Pp = sp.Poly(sp.expand(P), t, domain=sp.QQ)
    Qp = sp.Poly(sp.expand(Q), t, domain=sp.QQ)
    if Qp.is_zero:
        return None
    quo, rem = sp.div(Pp, Qp, domain=sp.QQ)
    if not rem.is_zero:
        return None
    for coeff in quo.all_coeffs():
        if not bool(coeff.q == 1):
            return None
    return sp.expand(quo.as_expr())

hits=[]
for c in range(0,args.c_max+1):
    for d in range(0,args.d_max+1):
        if (c+1+d) % 4 != 0:
            continue
        q = sp.expand(c*p + d)
        K = sp.cancel(((1+c)*p+d)/4)
        Kp = sp.Poly(sp.expand(K),t,domain=sp.QQ)
        if any(not bool(coeff.q == 1) for coeff in Kp.all_coeffs()):
            continue
        if K.subs(t,0) <= 0:
            continue
        for i in range(3):
            for j in range(3):
                D = sp.expand(p**i*K**j)
                E = sp.expand(p**(2-i)*K**(2-j))
                y = integer_polynomial_quotient(p*K+D, q)
                z = integer_polynomial_quotient(p*K+E, q)
                if y is not None and z is not None:
                    hits.append((c,d,i,j,sp.factor(q),sp.factor(K),sp.factor(y),sp.factor(z)))
print(f'searched_c=0..{args.c_max},d=0..{args.d_max}')
print('hits=',len(hits))
for h in hits[:50]: print(h)
