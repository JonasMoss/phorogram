# collect.py DIR: joins the runs in DIR/c and DIR/l into chords.csv and local.csv
import glob,sys
from collections import OrderedDict as D
def join(files,nk,out,head,extra):
    d=D()
    for f in sorted(files):
        for l in open(f):
            p=l.strip().split(',');d.setdefault(tuple(p[:nk]),[]).append([float(x) for x in p[nk:]])
    with open(out,'w') as o:
        o.write(head+'\n')
        for key,x in d.items():
            m=[sum(c)/len(x) for c in zip(*x)];m[1]=sum(r[1]**2 for r in x)**.5/len(x)
            o.write(','.join(list(key)+extra(key)+[f'{v:.3f}' for v in m])+'\n')
b=sys.argv[1]
join(glob.glob(b+'/c/*.csv'),3,'chords.csv','density,n,method,samples,loss,se,pilot_error',lambda k:['200' if k[1]=='1000' else '100'])
join(glob.glob(b+'/l/*.csv'),1,'local.csv','method,runs,loss,se,pilot_error,bins_per_length',lambda k:['1000'])
