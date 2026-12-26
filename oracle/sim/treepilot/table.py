"""By an AI agent. Tables for practical-first-estimate.md from results.csv."""
import csv,os,sys
R={}
for r in csv.reader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'results.csv'))):
    if r[0]!='n':R[r[1],int(r[0]),r[2]]=[float(x) for x in r[3:]]
N=[10**k for k in(3,4,5,6)];den=['slope','jumps','wave','normal','bump','box']
rules=[('Trees','trees'),('Trees, uniform points','trees, 5% uniform points added'),('Trees, $\\alpha=1$','trees, al=1'),('Best tree, shifts','best tree, price 6, shifts'),('Kernel','kernel'),('Dyadic histogram','dyadic histogram, price 6'),('RMG irregular','RMG irregular'),('RMG combined','RMG combined')]
best=lambda d,n:R.get((d,n,'best partition, 16384 steps'),R[d,n,'best partition'])
print('### loss');print('| $f$ | $n$ | Best partition | '+' | '.join(a for a,_ in rules)+' |');print('|---|---:|'+'---:|'*(len(rules)+1))
for d in den:
    for n in N:
        b=best(d,n);print(f'| {d} | $10^{len(str(n))-1}$ | {b[0]:.2f} | '+' | '.join(f'{R[d,n,k][0]:.2f} ({R[d,n,k][1]:.2f})' for _,k in rules)+' |')
print('### ratio');print('| $f$ | '+' | '.join(f'{a}, $10^{k}$' for a in('Trees','Kernel','RMG combined') for k in(3,4,5,6))+' |');print('|---|'+'---:|'*12)
for d in den:print(f'| {d} | '+' | '.join(f'{R[d,n,k][0]/best(d,n)[0]:.1f}' for k in('trees','kernel','RMG combined') for n in N)+' |')
print('### q');q=rules[:5];print('| $f$ | $n$ | '+' | '.join(a for a,_ in q)+' |');print('|---|---:|'+'---:|'*5)
for d in den:
    for n in N:print(f'| {d} | $10^{len(str(n))-1}$ | '+' | '.join(f'{R[d,n,k][2]:.2f} ({R[d,n,k][3]:.2f})' for _,k in q)+' |')
print('### uniform');print('| $n$ | '+' | '.join(a for a,_ in rules)+' |');print('|---:|'+'---:|'*len(rules))
for n in N:print(f'| $10^{len(str(n))-1}$ | '+' | '.join(f'{R["uniform",n,k][0]:.3f} ({R["uniform",n,k][1]:.3f})' for _,k in rules)+' |')
