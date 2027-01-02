"""Paired finite-block diagnostic. Run from this directory with Python 3 and g++."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,check_output
from statistics import mean,stdev
from math import sqrt
import csv
src=Path('cover.cpp').read_text()
src=src.replace('6> prices{0,.2,.4,.6,.8,1}', '4> prices{.24,.24,.24,.24}').replace('7> slopes{1.6,1.75,1.9,2.05,2.2,2.35,2.5}', '1> slopes{1.99}')
src=src.replace('constexpr int np=', 'constexpr double q[]={1,.85,.8,.75};\nconstexpr int np=')
src=src.replace('(score-s[p]+shift[p]*l)*factor','(score+(1-q[p])*(pow(g.low[j]-g.low[i],2)/(t*l)+t*l*l*l/12)-s[p]+shift[p]*l)*factor')
src=src.replace('(f[n+1][p]+g.area[n]-best[p])/T+shift[p]-t*h*h/6','((f[n+1][p]+g.area[n]-best[p])/T+shift[p]-(1+q[p])*t*h*h/12)/q[p]')
with TemporaryDirectory() as d:
    exe=d+'/pilot'
    run(['g++','-x','c++','-O3','-std=c++17','-fopenmp','-DFOCUS','-DREPS=256','-DSEED=301918','-o',exe,'-'],input=src.encode(),check=True)
    rows=list(csv.DictReader(check_output([exe]).decode().splitlines()))
    base=[]
    for i,q in enumerate([1,.85,.8,.75]):
        data=[float(row['gap'])*1.99**(1/3) for row in rows[i*256:(i+1)*256]]
        if not base: base=data
        gain=[x-y for x,y in zip(data,base)]
        print(q,mean(data),stdev(data)/16,mean(gain),stdev(gain)/16)
