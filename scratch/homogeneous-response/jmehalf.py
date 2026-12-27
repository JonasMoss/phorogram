from pathlib import Path
import ast,sys,math
d=sys.argv[1];w=sys.argv[2]; sc=sys.argv[3]
data=ast.literal_eval(Path('jme'+d+'.log').read_text().splitlines()[-1])
data=[v-110*max(i-71,0)**2 for i,v in enumerate(data)]
T=10**11
print('\n'.join(Path('midscore.in').read_text().splitlines()[:-2]))
print(70710678118,70710678119,math.floor(float(w)**1.5*T),math.ceil(float(w)**1.5*T),round(float(sc)*T),round(float(sc)*T),87000000000,87000000000)
print(*(x*(T//10**6) for x in data))
