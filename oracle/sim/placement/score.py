import numpy as np
D=np.loadtxt('phi.txt');C=.2192
m=D[:,0]>=6;r=D[m,0];w=1/D[m,2]
c=np.sum(w**2*(D[m,1]-C)*r**-.5)/np.sum(w**2/r);print('c for p=1/2, C fixed:',c)
def go(nm,x,f,g):
    dx=x[1]-x[0];f=f/(f.sum()*dx);I=((f*abs(g))**(2/3)).sum()*dx;J=(f*abs(g/f)**(2/3)).sum()*dx;U=(np.sqrt(f)*abs(g)).sum()*dx
    print(nm,'I %.3f J=E|score|^(2/3) %.3f'%(I,J),'relative excess, best placement, G/T=5,20,50:',[round(c/C/np.sqrt(l)*J**1.5/I,2) for l in(5,20,50)],'uniform:',[round(c/C/np.sqrt(l)*(x[-1]-x[0])**.5*U/I,2) for l in(5,20,50)])
x=np.linspace(-4.5,4.5,200001)+1e-7;f=np.exp(-x*x/2)/np.sqrt(2*np.pi);go('normal',x,f,-x*f)
x=np.linspace(-10,10,200001)+1e-7;f=np.exp(-abs(x))/2;go('laplace',x,f,-np.sign(x)*f)
x=np.linspace(-25,25,400001)+1e-7;k=2/(np.pi*np.sqrt(3));f=k*(1+x*x/3)**-2;go('t3',x,f,-k*4*x/3*(1+x*x/3)**-3)
