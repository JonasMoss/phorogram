exec(open('/workspace/jleft-isotonic.py').read().split('# Transfer')[0])
for a, d, alpha in [
    ("1.05", "1.09", "2.331"), ("1.09", "1.12", "2.3664"),
    ("1.12", "1.14", "2.378"), ("1.14", "1.16", "2.407"),
    ("1.16", "1.17", "2.415")
]:
    a,d,alpha = map(Q,(a,d,alpha))
    K = Q("1.329") if a < Q("1.12") else Q("1.329")-Q(".0422")
    pieces = 4
    for i in range(pieces):
        x, y = a+(d-a)*i/pieces, a+(d-a)*(i+1)/pieces
        score = (alpha-3*K*(d-y)/2)/y
        base=lower(x,y,score)
        limit = (base-Q('.8255'))/(1+x*x/Q('3.1'))/(1/y-Q('.358'))
        limit83 = (base-Q('.83'))/(1+x*x/Q('3.1'))/(1/y-Q('.352'))
        cap=lower(x,y,score,cap=Q('.15'))
        req=alpha-(cap-Q('.826'))*y/(1+x*x/Q('3.25'))
        print("d, maxp, maxp83, cap.15, req",float(y),float(limit),float(limit83),float(cap),float(req),flush=True)
