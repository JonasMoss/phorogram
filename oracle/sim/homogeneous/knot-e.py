"""One preselected bet, raw correction 0.0005, tail 0.00001, scale 5.5."""
from decimal import Decimal as D, getcontext, ROUND_FLOOR
import sys
getcontext().rounding=ROUND_FLOOR
v=[D(x) for x in open(sys.argv[1])]
assert 0<len(v)<=2048
e=D(1)
for x in v:
    e*=max(0,D('5.5')+x-D('.0005'))/D('5.50001')
print(len(v),sum(v)/len(v),e)
# Fixed 99% lower confidence bound, scanning raw thresholds in steps of 1e-5.
# Recompute the product directly with downward rounding at the chosen threshold.
def evidence(a):
    out=D(1)
    for x in v:
        out*=max(0,D('5.5')+x-D('.0005'))/(D('5.50001')+a)
    return out
if e>=100:
    lo,hi=0,100000
    while hi-lo>1:
        mid=(lo+hi)//2
        if evidence(D(mid)/100000)>=100:lo=mid
        else:hi=mid
    a=D(lo)/100000
    assert evidence(a)>=100
    print("raw",a,"e",evidence(a),"99% lower bound",D("1.58").sqrt().next_minus()*a/D(".225"))
