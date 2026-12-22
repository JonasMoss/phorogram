# paired difference Phi_N(0.1)-Phi_N(0), margin 5b. out/: main runs, out2/: fresh seed
import csv,numpy as np
def go(fa,fb,tag):
    R=lambda f:{x['rep']:x for x in csv.DictReader(open(f)) if x['target']=='pilot'}
    A,B=R(fa),R(fb);k=[i for i in A if i in B];assert all(A[i]['points']==B[i]['points'] for i in k)
    d=np.array([float(B[i]['m5'])-float(A[i]['m5']) for i in k])/30/float(A[k[0]]['n'])**.5
    m,e=d.mean(),d.std(ddof=1)/len(d)**.5;print(tag,len(k),f'{m:.4f} ({e:.4f}), Phi_N(0) {np.mean([float(A[i]["m5"]) for i in k])/30/float(A[k[0]]["n"])**.5:.4f}');return m,e
def pool(r): r=np.array(r);w=r[:,1]**-2;m=(w*r[:,0]).sum()/w.sum();print(f'  pooled {m:.4f} ({w.sum()**-.5:.4f}) z {m*w.sum()**.5:.2f}')
pool([go(f'out/local_0_{N}.csv',f'out/local_.1_{N}.csv',f'main  N={N}') for N in(100,300,1000,3000)])
pool([go(f'out2/0-{N}.csv',f'out2/.1-{N}.csv',f'fresh N={N}') for N in(300,1000)])
