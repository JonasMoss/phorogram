"""Print equal-weight averages of within-law risk ratios and individual differences."""
from pathlib import Path
import csv
from statistics import mean

with Path(__file__).with_name("recursive.csv").open() as fp:
    rows = list(csv.DictReader(fp))
key = ("grid", "target", "dictionary", "method", "law")
data = {tuple(r[k] for k in key):r for r in rows}
assert len(data)==len(rows)
laws = list(dict.fromkeys(r["law"] for r in rows))
targets = list(dict.fromkeys(r["target"] for r in rows))
dicts = list(dict.fromkeys(r["dictionary"] for r in rows))
for g in ("32","64"):
    def ratio(target,d,method):
        return mean(float(data[g,target,d,method,law]["ise"])/
                    float(data[g,target,"Haar","Optimal",law]["ise"]) for law in laws)
    print(g,"Truth Stop, Prune, Optimal, then Optimal with",*targets[1:])
    for d in dicts:
        values = [ratio("Truth",d,m) for m in ("Stop","Prune","Optimal")]
        values += [ratio(t,d,"Optimal") for t in targets[1:]]
        print(d,*(f"{v:.3f}" for v in values))
print("64-cell Pair vs Haar (ISE, difference and paired SE in thousandths)")
for law in laws:
    for t in targets:
        r=data["64",t,"Pair","Optimal",law]
        print(law,t,*(f"{1000*float(r[k]):.3f}" for k in ("ise","vs_haar","paired_se")))
