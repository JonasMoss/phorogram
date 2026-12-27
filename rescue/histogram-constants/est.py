exec(open('evalb.py').read().split('for k in')[0])
from newb import quad,pi,exp,sqrt
def f(t):
 d=t*t*(t/np.sqrt(8)/np.tanh(t/np.sqrt(8))+t/2)
 w=(np.exp(-d*A))*np.exp(t)/np.sqrt(1+t/4)
 v=np.exp(t-V*t*t-A*t**3/2-.5*t**4*(J+D/(1+t/4)))/(1+t/4)**.5
 return np.array([w.mean(),v.mean(),w.mean()*t*t/12,v.mean()*t*t/12,np.mean(w*J)*t**3,np.mean(v*J)*t**3])/np.pi/np.sqrt(t)
print(quad_vec(f,0,8)[0])
for r in [1,1.25,1.5,1.75,2,2.25,2.5]:
 b=r*r/12+quad(lambda t:(t*t-r*r)*f(t)[1]/12,0,r)[0]+quad(lambda t:(t*t-r*r)*f(t)[0]/12,r,8)[0]
 print(r,b)
