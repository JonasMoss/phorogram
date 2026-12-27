exec(open('/workspace/zero-check.py').read().split('for row in [')[0])
for a_ in range(111,114):
 a=Q(a_,100)
 b=a+Q(1,100)
 x=[]
 for u_ in range(100,109):
    u=Q(u_,100)
    d=a/u**2
    J=saving(d,b/u**2)
    target=(1+2/u**3)*Q('0.8255')/3+u*(Q('1.329')-J)
    x.append((round(float(target),6),float(u),round(float(J),6)))
 print(a,x[0],min(x))
