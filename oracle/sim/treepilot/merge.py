"""By an AI agent. python3 merge.py raw files > results.csv: means and standard errors (samples minus one) of the output of study.cpp."""
import csv,sys,math
R={}
for f in sys.argv[1:]:
    for n,d,k,i,a,b,c in csv.reader(open(f)):R.setdefault((int(n),d,k),{})[int(i)]=(float(a),float(b),float(c))
print('n,density,rule,loss,loss_se,q_loss,q_se,bins,samples')
def ms(x):
    m=sum(x)/len(x);return m,math.sqrt(sum((y-m)**2 for y in x)/max(1,len(x)-1)/len(x))
for (n,d,k),v in sorted(R.items(),key=lambda z:z[0][:2]):
    assert sorted(v)==list(range(len(v))),(n,d,k)
    a,b,c=zip(*(v[i] for i in sorted(v)));print('%d,%s,"%s",%.4f,%.4f,%.4f,%.4f,%.1f,%d'%(n,d,k,*ms(a),*ms(b),sum(c)/len(c),len(v)))
