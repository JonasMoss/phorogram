exec(open('jme.py').read().split('exec(src)')[0])
src=src[:src.index('  h=1+')] + '''
  sd=sd/k
  y=-Q0
  h=1+y/d
  gap=ls-d
  cost+=h*h*gap**3/(12*ls*(1+w0*gap**2/(5*d*d)))
  z0=y/sd
  cost-=sd**2*((z0**2+1)*ndtr(z0)+z0*np.exp(-z0*z0/2)/(2*np.pi)**.5)/(2*w0)
''' +src[src.index('  return ((cost'):]
src=src.replace('1.3,.4,.04','.6,3,.04').replace('(.001,3)','(.001,100)').replace('(.0,3)','(-1,d-.01)')
exec(src)
for d in (1.55,1.9,2.5,2.543,1.52,1.53,1.54,1.557,1.56,1.57,1.585,1.6,1.7,1.8,2,2.1,2.2,2.3,2.4):opt2(d)
