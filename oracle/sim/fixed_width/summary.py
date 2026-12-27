"""Read local.cpp output on stdin and summarise paired grid comparisons."""
import csv, statistics as stats, sys
from collections import defaultdict
rows=defaultdict(dict)
for r in csv.DictReader(sys.stdin):
    L,mesh,rep,c,p,loss,bias,noise,count=map(float,r.values())
    assert abs(loss-bias-noise)<1e-8 and count*c<=1+1e-10
    rows[L,mesh,c,p][rep]=(loss,count)
def mean_se(xs):
    return (stats.mean(xs),stats.stdev(xs)/len(xs)**0.5)
print("length,mesh,c,price,reps,mean_loss,se,mean_count_per_length,loss_minus_zero,paired_se")
for (L,mesh,c,p),group in sorted(rows.items()):
    base=rows[L,mesh,c,0.]
    assert len(group)==48
    assert all(cnt<=base[i][1] for i,(_,cnt) in group.items())
    a,b=mean_se([v[0] for v in group.values()])
    diff,se=mean_se([v[0]-base[i][0] for i,v in group.items()])
    print(','.join(f'{v:.7g}' for v in (L,mesh,c,p,len(group),a,b,stats.mean(v[1] for v in group.values()),diff,se)))
