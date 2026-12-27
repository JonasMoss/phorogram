from scipy.optimize import minimize
d=.945;r=.8255;m0=1.1661/3.3
def obj(x,p):
 w,u=x
 b=2-2/u**3
 return (3-2*w)*r+w*1.329*u-(9/16*w*b*(p*(3-2*w))**2)**(1/3)
for a,b in [(.32,.43),(.43,.54),(.54,.64),(.64,.73),(.73,.80),(.80,.86),(.86,.90),(.90,.92)]:
 p=(a+b)/2
 x=minimize(lambda x: obj(x,p),[.65,1.12],bounds=[(0,1),(1,1.4)],tol=1e-9)
 w,u=map(lambda x:round(x,3),x.x)
 A=obj((w,u),a);B=obj((w,u),b)
 q=round(min(b,max(a,2*b-a-2*d*(A-B))),3)
 target=max(A*d-(q-a)/2,B*d+b-q)
 print(a,b,q,w,u,round(target,7), round(target/d-obj((w,u),q),7))
