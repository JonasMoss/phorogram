import csv,numpy as np
from collections import defaultdict
from pathlib import Path
from hashlib import sha256
assert sha256(Path('test.csv').read_bytes()).hexdigest() == 'ceb81295addad3dd9cbc611603f212a2a642badad34d4a9f67076fda28b3180c'
data=defaultdict(list)
for row in csv.DictReader(open('above.csv')):
    data[row['density']].append(row)
assert sum(map(len,data.values()))==3200
data['benchmark']=[r for a in list(data.values())[:17] for r in a]
with open('effects.csv','w') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow('density variant reps changed agreement_count mean_m risk_ratio paired_difference paired_se relative_change_percent exact'.split())
    for d,a in data.items():
        def vec(key):return np.array([float(r[key]) for r in a])
        y=vec('original_loss')/vec('fixed')
        for label in ('original','no_guard','no_cutoff','new'):
            x=vec(label+'_loss')/vec('fixed')
            m=vec(label+'_m')
            out=[d,label,len(a),sum(m!=vec('original_m')),sum(vec('agree')),np.mean(m),np.mean(x),np.mean(x-y),np.std(x-y,ddof=1)/len(a)**.5,100*(np.mean(x)/np.mean(y)-1),np.mean(m==vec('oracle_m'))]
            w.writerow(out)
            if d in ('benchmark','uniform','tilt025','tilt05','weak') or out[3]: print(*[round(z,5) if isinstance(z,float) else z for z in out])
