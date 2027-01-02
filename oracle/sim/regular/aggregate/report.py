import csv,sys,numpy as np
from collections import defaultdict
def report(phase,ref):
    data=defaultdict(lambda:defaultdict(list))
    for d,n,seed,lo,hi,risk,rule,i,y,m in list(csv.reader(open(phase+'.csv')))[1:]:
        data[n,d][rule].append((float(y)/float(risk),int(m),int(m)==int(hi),int(seed),int(i)))
    with open(phase+'-summary.csv','w') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow('n density rule ratio se exact avg_bins at_upper paired_diff_vs_reference paired_se'.split())
        print('n density',*next(iter(data.values())))
        for (n,d),group in data.items():
            print(n,d,end=' ')
            for label,rows in group.items():
                a=np.array(rows);y=a[:,0]
                assert np.array_equal(a[:,3:],np.array(group[ref])[:,3:])
                diff=y-np.array(group[ref])[:,0]
                se=lambda x:x.std(ddof=1)/np.sqrt(len(x))
                w.writerow([n,d,label,y.mean(),se(y),np.mean(a[:,1]==np.array(group['hindsight'])[:,1]),a[:,1].mean(),a[:,2].mean(),diff.mean(),se(diff)])
                print('%.3f'%y.mean(),end=' ')
            print()
if __name__=='__main__':report(*sys.argv[1:])
