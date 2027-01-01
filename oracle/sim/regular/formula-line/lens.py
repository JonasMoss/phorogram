# Deterministic checks of the two-lens construction (section 8.3 of notes/regular-formula-line.md at commit cfc6952c).
# (a) the profile: sup_u[g1(u)+g2(u+w)] = T(w) on |w|<=1/8 and <= T(w) elsewhere.
# (b) exact risk of grids with free origin on R, triangle base density, N=1e4: least risk over the origin as a function of 1/h.
import numpy as np
LD=np.longdouble
def cut(x,a,b):  # smooth, 1 on |x|<=a, 0 on |x|>=b
    y=np.clip((np.abs(np.asarray(x,float))-a)/(b-a),0,1); g=lambda t:np.where(t>0,np.exp(-1/np.where(t>0,t,1)),0)
    return g(1-y)/(g(1-y)+g(y))
def T(w,j): return 3*w**2+w**3/j**2+2*(1+w/j**2)
def th1(u): return cut(u,.5,.75)*np.sqrt(np.clip(1-np.asarray(u,float)**2,0,None))
def ghat(v,j):  # min over |w|<=1 of T(w)-1+(v-w)^2 (Newton)
    v=np.asarray(v,float); w=v/4
    for _ in range(30): w=w-(6*w+3*w**2/j**2+2/j**2-2*(v-w))/(8+6*w/j**2)
    return T(w,j)-1+(v-w)**2
def th2(v,j):
    v=np.asarray(v,float); o=np.zeros_like(v); k=np.abs(v)<1; o[k]=cut(v[k],.625,1)*np.sqrt(ghat(v[k],j)); return o
def profile(j):
    u=np.linspace(-1.2,1.2,4801); w=np.r_[np.linspace(-1/8,1/8,41),np.linspace(-j*j/2,j*j,3001)]
    s=np.array([(th1(u)**2+th2(u+x,j)**2).max()-T(x,j) for x in w])
    print("profile j=%d: |sup-T| on |w|<=1/8: %.1e; largest sup-T on -j^2/2<=w<=j^2: %.1e"%(j,np.abs(s[:41]).max(),s.max()))
B=2/3; F2=1/3*(2/3)**2*3  # triangle on [-1,2], peak 2/3 at 1
def F0(x):
    x=np.clip(x,-1,2); return np.where(x<1,(x+1)**2/LD(6),1-(2-x)**2/LD(3))
def risk(mu,b,N,j,n,k,two=True):
    J=np.arange(int(np.floor(-mu))-2,int(2*mu)+4).astype(LD); e=(J+LD(b))/LD(mu); Fe=F0(e)
    i=np.abs(e)<.3; x=(j*N*e[i]).astype(float); Fe[i]+=k*((th1(x) if two else 0)+(th2(x-j*j,j) if two else np.where(np.abs(x-j*j)<1,cut(x-j*j,.625,1)*np.sqrt(np.abs(T(x-j*j,j))),0)))
    p=np.diff(Fe); return float(LD(mu)/n+(1+LD(1)/n)*(LD(F2)-LD(mu)*(p*p).sum()))
if __name__=="__main__":
    for j in (3,5,10): profile(j)
    N=10000
    for j in (3,4):
        n=round(6*N**3/B); k=np.sqrt(B/(24*N**3*j**4)); g=np.sqrt(F2*N*np.log(N))/n
        w=np.r_[-3,-1.5,-1,-.6,-.4,-.25,np.linspace(-1/8,1/8,9),.25,.4,.6,1,1.5,3]
        ph=lambda mu:np.r_[np.linspace(-.8,.8,81)/j,np.linspace(.8/j,1-.8/j,12)]  # phase = u/j near lens 1
        R=[];S=[];U=[]
        for x in w:
            mu=N/(1+x/j**2); r=[risk(mu,b,N,j,n,k) for b in ph(mu)]; R.append(min(r)); U.append(j*ph(mu)[int(np.argmin(r))]); S.append(risk(mu,0,N,j,n,0.))
        lev=1.5*N/n-F2/n-N/(n*j**4)
        print("free origin, N=%d j=%d, units of gamma_n: 1/h-N, (min over origin)-level, without lenses minus level, best u, 3w"%(N,j))
        for x,r,s,u in zip(w,R,S,U): print("%8.1f %8.3f %8.3f %6.2f %6.2f"%(N/(1+x/j**2)-N,(r-lev)/g,(s-lev)/g,u,3*x))
        q=[(risk(N/(1+x/j**2),0,N,j,n,k,False)-lev)/g for x in w]
        print("origin 0, one lens:",*("%.3f"%y for y in q))
