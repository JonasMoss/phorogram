from pathlib import Path
s=Path('/workspace/phorogram/oracle/sim/homogeneous/check-wide-projection.py').read_text()
s=s.replace('    return D, sigma2.sqrt(), I(Q(frob, 4*S**6)).sqrt()', '''    # Schur complement after retaining the rank-one term 6 vv^T.
    diff = D-I(".3039")
    remainder = (sigma2-diff*diff)/(D-6*odd)
    assert remainder.lo > I(".0317").hi
    return D, sigma2.sqrt(), I(Q(frob, 4*S**6)).sqrt()''')
s=s.replace('weights, rate, end):','weights, rate, end, gap):')
s=s.replace('c0 = (row+mult*l).hi','c0 = (row+mult*l-gap*l*l/(rate*rate)).hi').replace('I(D.lo, D.lo)/(4*rate*rate)','(I(D.lo, D.lo)+gap)/(4*rate*rate)').replace('rate, end = 32','rate, end = 56')
s=s.replace('spectrum(16384)', 'spectrum(32768)').replace('odd_projection(1536,','odd_projection(3072,')
s=s.replace('def projected_check():',Path('/workspace/extra_v.py').read_text()+'\ndef projected_check():')
s=s.replace('    for floor, target, first, second in [','''    check_ramps(T)
    for floor, target, first, second in [
        ("2.543", ".8255", ".01210", ".00148"),''')
s=s.replace('        cost = projected_cost(t, T, even, odd, D, sigma, M, weights, rate, end)','''        gap = I(".0317") if floor == "2.543" else I(0)
        cost = projected_cost(t, T, even, odd, D, sigma, M, weights, rate, end, gap)''')
s=s.replace('        risk = (d*d*d/12+base-cost-extra)/d','''        if floor == "2.543":
            extra = ramp_charge(t, sd)
        risk = (d*d*d/12+base-cost-extra)/d''')
Path('/workspace/zero-projection.py').write_text(s)
