from regular import select as regular_select
import csv
import numpy as np
from selector import select
from experiment import sample,families
# Use exactly the simulation definitions, including additions in the main block.
for l in open('experiment.py'):
    if l.startswith('    families.update('):
        import ast
        families.update(ast.literal_eval(l.strip()[len('families.update('):-1]))
checked=0
for row in csv.DictReader(open('test.csv')):
    if int(row['id']) or int(row['seed'])%100 or row['rule'] not in ('single','pair'):continue
    n=int(row['n'])
    X,F,f2=sample(np.random.default_rng(int(row['seed'])),row['density'],n,100)
    x=X[0]
    m=select(x,row['rule'])
    assert m==int(row['bins'])
    if row['rule']=='single':assert regular_select(x)==m
    counts,e=np.histogram(x,bins=m,range=(0,1))
    p=np.diff(F(e))
    assert abs(f2-m*p@p+m*np.sum((counts/n-p)**2)-float(row['loss']))<1e-10
    checked+=1
assert checked==68
# Fixed-pair full refits vs closed-form leave-one-out score.
rng=np.random.default_rng(123)
for j in range(100):
    n=50
    u=np.arange(65)/64
    x=rng.random(n)
    h=np.maximum(0,1-abs(64*u[:,None]-[j%20,42+j%23])/[6,10])
    h-=(h[:-1]+h[1:]).sum(0)/128
    h/=np.sqrt(((h[:-1]**2+h[1:]**2+h[:-1]*h[1:]).sum(0))/192)
    A=np.array([np.interp(x,u,v) for v in h.T]).T
    gram=(h[:-1].T@h[:-1]+h[1:].T@h[1:])/128-np.diff(h,axis=0).T@np.diff(h,axis=0)/384
    mean=A.mean(0); beta=np.linalg.solve(gram,mean)
    loo=np.mean([a@np.linalg.solve(gram,np.delete(A,i,axis=0).mean(0)) for i,a in enumerate(A)])
    d=-h.min(0); rho=-np.prod(d)
    cross=rho-d@mean[::-1]
    trace=((A*A).mean(0).sum()-2*rho*cross)/(1-rho**2)
    norm=mean@((mean-rho*mean[::-1])/(1-rho**2))
    assert abs((2*trace-(n+1)*norm)/(n-1)-(beta@gram@beta-2*loo))<1e-10
print('68 decisions and losses plus 100 fixed-pair leave-one-out checks passed')
