exec(open('/workspace/jupper.py').read().split('if __name__\'')[0] if False else open('/workspace/jupper.py').read().rsplit('if __name__',1)[0].replace('if len(par)>4:a=np.interp(x,np.linspace(0,1,len(par[4:])),par[4:])','if len(par)>4:a-=par[4]*x**par[5]'))
for d in [2.541]:
 for power in [4,6,8,10,12,16,20,24,28]:
  par=[.99,1,.25,2,.40,power]
  res=so.minimize(lambda y:trial(y,d),par,bounds=[(.96,.998),(1,1),(.0,.5),(2,2),(.01,.7),(power,power)],tol=1e-10)
  print(res.x);trial(res.x,d,True)
