from pathlib import Path
base=Path('phorogram/oracle/sim/homogeneous/check-area.py').read_text().split('for row in [')[0]
base=base.replace('def excursion(d):', 'def excursion(d, cap=None):').replace('        area += edge(i)', '''        if cap is not None:
            # Cut off the standardised integral at a lower bound on r_0.
            assert cap > 0
            t = cap*S/(root(w/2)+1)
            x = q*t+t*t/2
            den = 1
            for j in range(12,0,-1):
                den = 1+x*den/j
            mills = Q(max(0, (mills-1/(den*(q+t)))*S//1),S)
        area += edge(i)''')
exec(base)
caps=[None,Q('.1'),Q('.2'),Q('.3'),Q('.4')]
for d in [Q('.95'),Q(1),Q('1.05'),Q('1.1'),Q('1.15'),Q('1.2')]:
 print(d, *(float(2*d*excursion(d,c)) for c in caps),flush=True)
