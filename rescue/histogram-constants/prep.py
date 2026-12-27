from pathlib import Path
s=Path('/workspace/scratch/chord.py').read_text()
s=s.replace('Arb certificate for the parabolic lower bound on C in section 3c.','''Interval proof of the lower bound in brownian-constant.md, section 3c.

Tested with python-flint 0.9.0. Arb encloses the integral through
frequency 32. The Airy equation bounds the rest.
''').replace('from math import comb','from math import comb, prod\n').replace('ctx.prec = 96','''if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")

ctx.prec = 100''')
s=s.replace('    P = [','    # First differentiate the numerator and denominator separately.\n    P = [').replace('seq.append((X+z/2)*seq[j]+(j*one/2)*seq[max(0, j-1)])','''term = (X+z/2)*seq[j]
            if j:
                term += (j*one/2)*seq[j-1]
            seq.append(term)''').replace('j*D[max(0, j-1)]','(j*D[j-1] if j else 0)').replace('    for j in range(1, 5):','    # Recover the derivatives of the quotient by the product rule.\n    for j in range(1, 5):').replace('comb(j,k)','comb(j, k)')
s=s.replace('def transform(z):','''def transform(z, charge):
    """M_3(z) - charge M_0(z), and the Airy denominator."""''').replace('    e, ep,', '''    if d.contains(0):
        return acb("nan"), d
    e, ep,''').replace('    d0 =','\n    # Integrals over [a, infinity) of x^j times f^2, f f_x and f_x^2.\n    d0 =').replace('j*V[max(j-1, 0)]','(j*V[j-1] if j else 0)').replace('def prod(i, j):','def pair(i, j):\n        """Integral of x^j times consecutive z derivatives of f."""').replace('comb(3,i)*prod(i,3-i)','comb(3, i)*pair(i, 3-i)').replace('-h*prod(0,0)','-charge*pair(0, 0)').replace('    m, d = transform(t*1j)','    # The integrand is meromorphic, with zeros of d guarded above.\n    m, d = transform(t*1j, h)')
s=s[:s.index("if __name__")]+'''def certify():
    radius = 32
    main = acb.integral(integrand, 0, radius, rel_tol=1e-11, abs_tol=1e-11)
    assert main.is_finite()
    # |M_3(it) - h M_0(it)| <= M_3(0) + h M_0(0).
    mass, d = transform(acb(0), -h)
    factor = prod(range(3, 7))*prod(range(9, 13))
    tail = mass.real*factor/(11*radius**11*d.real**2)
    assert 0 < tail < arb("1e-10")
    K = h+2*(2/c)**2/(2*arb.pi())*(main.real+tail)
    assert 0 < K < arb("1.65712")
    C = (27/(8192*K)).root(3)
    assert C > arb("0.125759")
    print("Integral on [0, 32]", main.real)
    print("Absolute tail at most", tail.upper())
    print("Chord remainder at most", K.upper())
    print("C at least", C.lower())


if __name__ == "__main__":
    certify()
'''
Path('oracle/sim/constc/chord.py').write_text(s)
