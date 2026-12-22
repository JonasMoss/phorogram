import numpy as np
a=np.loadtxt('identities_m100.txt.gz');K=2/3**.5
Bs=list(dict.fromkeys(a[:,1]))
def g(b,c): return a[a[:,1]==b][:,c]
n=min(len(g(b,3)) for b in Bs)
ms=lambda x:"%.4f(%.4f)"%(x.mean(),x.std()/len(x)**.5)
print("reps",n)
for b in Bs:
  G=lambda c:g(b,c)[:n]
  print("B",b,"rho.2",ms(G(7)),"rho.1",ms(G(6)),"energy",ms(G(11)))
  for q in range(4): print("   R",[4,7,10,14][q],"chi",ms(G(12+3*q)),"slope rho",ms(G(13+3*q)),"slope u'",ms(G(14+3*q)))
for lo,b,hi in [(.9,1,1.1),(1.35,1.5,1.65),(2.7,3,3.3)]:
  d=(g(hi,7)[:n]-g(lo,7)[:n])/(hi-lo)
  # fixed a: predicted chi=(2/3)B d/dB E rho_a -(1/3)E X rho_a'
  print("B",b,"psi'",ms(d),"(psi+2B psi')/3 =",ms((g(b,7)[:n]+2*b*d)/3))
