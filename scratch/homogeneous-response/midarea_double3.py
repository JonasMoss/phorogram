from math import *
def mg(q):
 return (1+q*q)*2*exp(q*q/2)
def cost(K, tau, delta,N,gamma=.4):
 q=(sqrt(4*tau*tau+6*K)-2*tau)/3
 q1,q2=q,q
 def opt(u):return max(0,(2*(u-gamma*tau)+sqrt((u-gamma*tau)**2+6*K))/3)
 T=0
 for i in range(N):
   u=i*delta;v=u+delta
   q1=opt(u);q2=opt(-v)
   l=2*q1*(K-max(q1-u,0)**2/2)
   r=2*q2*(K-max(q2+v,0)**2/2)
   a=2*(q1+q2)
   T+=2*exp(-l-r)*4*exp(2*(q1*q1+q2*q2)*tau)*(.5+.5*erf(q1*sqrt(2*tau)))*(.5+.5*erf(q2*sqrt(2*tau)))*(K/a+2/a**2)
 u=N*delta
 q=opt(u)
 a=2*q
 T+=4*(.5+.5*erf(q*sqrt(2*tau)))*exp(-a*(K-max(q-u,0)**2/2)+tau*a*a/2)*(K/a+2/a**2)
 a=(K-u*tau)/tau
 T+=4*exp(-(K-u*tau)**2/(2*tau))*(K/a+2/a**2)
 return T*2/tau/1.12
for K in [2.6,2.7,2.8,2.9,3,3.1,3.2,3.3,3.4,3.5]:
 v,(tau,delta,N)=min((cost(K,i/100,delta,N,2),(i/100,delta,N)) for i in range(3,24) for delta in [.1,.125,.15,.2,.25,.3,.35,.4,.5] for N in range(2,12))
 print(K,v,tau,delta,N)
