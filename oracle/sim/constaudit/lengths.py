import csv
from statistics import mean,stdev
def report(k,data):
    ratios=[sum(col)/sum(r[0] for r in data) for col in zip(*[r[1:] for r in data])]
    print(k, *(round(v,4) for v in ratios), round(sum(ratios),4))
    print('SE',*(round(stdev((r[i+1]-ratio*r[0]) for r in data)/mean(r[0] for r in data)/len(data)**.5,4) for i,ratio in enumerate(ratios)))
with open('renew.csv') as f:
    report('renew',[[int(r['M'])/16,*[int(r[k]) for k in 'abcde']] for r in csv.DictReader(f)])
batches={}
with open('hist.csv') as f:
    for r in csv.DictReader(f):
        G=int(r['G'])
        n=G*int(r['T'])
        batches.setdefault(G,[]).append([(n-2*(n//10))*G**(-.8),*[int(r[k]) for k in ['a','b','c1','d','e']]])
for k,data in batches.items():
    if len(data)>1:report(k,data)
for k,data in batches.items():
    if len(data)>1:
        print(k, end=' ')
        for s in (2,3,4):
            short = [sum(row[1:s+1])/row[0] for row in data]
            long = [sum(row[s+1:])/row[0] for row in data]
            print(*[f'{x:.4f}' for x in (mean(short),stdev(short)/len(data)**.5,mean(long),stdev(long)/len(data)**.5)],end=' ')
        print()
