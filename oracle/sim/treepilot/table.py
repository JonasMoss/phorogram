"""By an AI agent. Tables for practical-first-estimate.md from results.csv. The first one is in the note."""
import csv,os
R={}
for r in csv.reader(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'results.csv'))):
    if r[0]!='n':R[r[1],int(r[0]),r[2]]=[float(x) for x in r[3:]]
N=[10**k for k in(3,4,5,6)];den=['slope','normal','bump','wave','jumps','box'];BP='best partition'
main=[('Trees','trees'),('Kernel','kernel'),('Dyadic histogram','dyadic histogram, price 6'),('RMG irregular','RMG irregular'),('RMG combined','RMG combined')]
var=[('Trees','trees'),('$\\theta_0=0.05$','trees, theta0=0.05'),('$\\theta_0=0$','trees, theta0=0'),('Best tree','best tree'),('$\\alpha=1$','trees, alpha=1')]
num=[('Trees','trees'),('4 shifts','trees, 4 shifts'),('64 shifts','trees, 64 shifts'),('No shortcut','trees, no shortcut')]
def table(title,cols,j=0,ds=den,best=False,dig=2,ns=N):
    print('\n## '+title+'\n\n| $f$ | $n$ | '+('Best partition | ' if best else '')+' | '.join(a for a,_ in cols)+' |\n|---|---:|'+'---:|'*(len(cols)+best))
    for d in ds:
        for n in ns:
            c=['%.*f (%.*f)'%(dig,R[d,n,k][j],dig,R[d,n,k][j+1]) if (d,n,k) in R else '' for _,k in cols]
            if any(c):print(f'| {d} | $10^{len(str(n))-1}$ | '+('%.2f | '%R[d,n,BP][0] if best else '')+' | '.join(c)+' |')
print('By an AI agent. Output of table.py. Mean losses, in brackets the standard error. Units: n^(-2/3) int (f|f\'|)^(2/3), for the uniform density 1/n.')
table('Loss of the histogram',main,best=True)
print('\n## Ratio of the mean losses to the best partition\n\n| $f$ | '+' | '.join(f'{a}, $10^{k}$' for a in('Trees','Kernel','RMG combined') for k in(3,4,5,6))+' |\n|---|'+'---:|'*12)
for d in den:print(f'| {d} | '+' | '.join('%.1f'%(R[d,n,k][0]/R[d,n,BP][0]) for k in('trees','kernel','RMG combined') for n in N)+' |')
table('Variants of the rule, loss of the histogram',var)
table('Variants of the rule, loss of the first estimate',var+[('Kernel','kernel')],2)
table('Shifts and shortcut, loss of the histogram',num,ns=N[:1])
table('Uniform density, loss of the histogram',main+var[1:],ds=['uniform'],dig=3)
b=max(v[0] for (d,n,k),v in R.items() if k=='cells above the cap');print('\nLargest mean number of cells above the cap: %g'%b)
