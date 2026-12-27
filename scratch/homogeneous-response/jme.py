src=open('midnoise_model8.py').read().split('for d in (')[0]
src=src.replace('Q0,w0=x','Q0,w0,B=x').replace('jcost=weight','''
  def conv(s):
    def tri(i,j):
      return sum(ci*cj*max(0,s+xi+xj)**3 for xi,ci in [(-i,1),(0,-2),(i,1)] for xj,cj in [(-j,1),(0,-2),(j,1)])/(6*i*i*j*j)
    return ratio**2*tri(d,d)+2*ratio*(1-ratio)*tri(d,l)+(1-ratio)**2*tri(l,l)
  b0,b1,b2,b3,b4=[conv(i*d/2) for i in range(5)]
  c0,c1,c2=k*k*2*(b0-b2),k*k*(b1-b3),k*k*(2*b2-b0-b4)
  sa,sb=np.sqrt([(3*c0+c2-4*c1)/2,(c0-c2)/2])
  t0=(np.arange(80)+.5)*np.pi/160
  q0=(sa*np.cos(t0)-sb*np.sin(t0))**2/2
  gain=np.mean(q0*(-np.expm1(-B/q0)))
  jcost=weight''').replace('r*r*(1-d/ls)','(r*r-B)*(1-d/ls)+gain').replace('1.3,.1,.56','1.3,.4,.04,.57').replace('(.01,3),(.35,.95)','(.001,3),(.0001,.8),(.35,.95)').replace('(.5,3)','(.0,3)').replace('(d,8)','(d,15)').replace('(.00001,2)','(.00001,6)')
exec(src)
for d in (1.55,1.9,2.5,2.543,1.52,1.53,1.54,1.56,1.57,1.585,1.6,1.7,1.8,2,2.1,2.2,2.3,2.4):opt2(d)
