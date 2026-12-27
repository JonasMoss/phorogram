from pathlib import Path
folder=Path('oracle/sim/constc')
base=Path('/workspace/scratch/upb/noise.py').read_text()
base=base.replace('def moment_bounds(x, mesh):','def moment_bounds(x, mesh, weighted=False):').replace("    A = B = D = arb(0)","    A = B = D = R = arb(0)").replace('                D += 2*coeff*v*s','''                D += 2*coeff*v*s
                if weighted:
                    # For the weight 4su, undo the reflection on u.
                    # Use Jensen with the original weight for sigma.
                    # For H, r-s integrates the same secant against 1-u.
                    factor = row[0][1] if coeff == weights[0] else r-s
                    R += 8*coeff*v*factor''').replace('        D += 3*v*s','        D += 3*v*s\n        if weighted:\n            R += 12*v*v').replace("    return A, B, D\n","    return (A, B, D, R) if weighted else (A, B, D)\n").replace("for coeff, (u, v), (r, s) in zip(weights, prefix, other):","for k, (coeff, (u, v), (r, s)) in enumerate(zip(weights, prefix, other)):").replace("if coeff == weights[0]","if k == 0")
base=base.replace('bias_gain = noise_gain = tail','bias_gain = noise_gain = simple_gain = tail').replace('            noise_gain += gain*f','''            noise_gain += gain*f
            simple_gain += (one/4-1/(4+t)-t**3/(720*(1+t/4)**2))*f''').replace('    q = one/4','    q0 = one/4-4*simple_gain/(pi*n)\n    q = one/4').replace('    print("Noise <=', '    print("Noise before reflection <=", q0.upper())\n    assert q0 < arb("0.219699")\n    print("Noise <=')
(folder/'excursion.py').write_text(base)
split=Path('/workspace/scratch/split.py').read_text().replace('0.062483','0.062330').replace('0.219699','0.219178').replace('certify(120,64)','certify(192,96)').replace('m0,m1,m2,m3,m4,m5,m6 = ms','m0 = ms[0]').replace('table(j)\n        # Moments', 'table(j)\n        # Moments').replace('    print(n,m,','    assert save > arb("0.037410")\n    assert upper < arb("0.249")\n    print(n,m,')
split=split.replace('class Cell:', 'class Cell:').replace('    def span(x):','    def span(x):').replace('    def __mul__(x, y):','    def __mul__(x, y):\n        # Split the product of the displacements equally between factors.').replace('    def low(x):','    def low(x):\n        """Lower bound on the cell average."""').replace('    def sd(x):','    def sd(x):\n        """Upper bound on the standard deviation on the cell."""').replace('    for i,q in enumerate(X):','    # Covariance correction after taking an exponential tangent.\n    for i,q in enumerate(X):').replace('            j = round','            j = round').replace('    for i in range(1,n):','    # Omit the first strip on each axis. All savings are nonnegative.\n    for i in range(1,n):').replace('                scale =','                # Floating point only selects trial frequencies. Any work.\n                scale =')
(folder/'split.py').write_text(split)

