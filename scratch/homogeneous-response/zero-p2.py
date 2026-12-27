exec(open('/workspace/zero-surv.py').read().split('a=np.arange(-1.8')[0])
jj=survival(.25,16,60)
xx=np.linspace(-5,5,2001);yy=jj(xx)
j=lambda t:np.interp(t,xx,yy)
exec(open('/workspace/zero-pair.py').read().split('\n',1)[1].replace('[1.1,1.6]','[1.1,1.2,1.9]').replace('np.arange(.1,1.5,.1)','np.arange(.6,1.1,.1)'))
for d in [1.09,1.10,1.11,1.12,1.16,1.2,1.25]:
 print(d,2*d*quad(lambda l:weight(l)*extra(l,d),2*d,6)[0])
