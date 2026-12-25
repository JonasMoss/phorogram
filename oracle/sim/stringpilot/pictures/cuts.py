# Writes an SVG (v.svg or w.svg), the source of notes/adaptive-splitting-cuts.png
import random
random.seed(8); n=60; X=sorted(random.random()**.5 for _ in range(n))
# possible cuts: (position, count to the left)
K=[(0,0)]; E=[0]+X+[1]
for i in range(n+1):
    a,b=E[i],E[i+1]; K+=[(a+(b-a)*t/4,i) for t in (1,2,3)]
    if i<n:K+=[(b,i),(b,i+1)]
K.append((1,n))
def cost(p,q):
    a,b=p[0],q[0]; m=(q[1]-p[1])/n
    if b-a<1e-12:return 0 if m==0 else 1e9
    return m*m/(b-a)-2*(m/(b-a))*(b*b-a*a)+4/3*(b**3-a**3)
def best(i,j):
    B={i:(0,None)}
    for k in range(i+1,j+1):B[k]=min((B[t][0]+cost(K[t],K[k]),t) for t in range(i,k))
    out=[j]
    while out[-1]!=i:out.append(B[out[-1]][1])
    return out[::-1]
low=[0]+[k for k in range(len(K)) if K[k][0] in X and K[k][1]==X.index(K[k][0])]+[len(K)-1]
h=[]
for k in low:
    p=K[k]
    while len(h)>1:
        a,b=K[h[-2]],K[h[-1]]
        if (b[1]-a[1])*(p[0]-b[0])>=(p[1]-b[1])*(b[0]-a[0]):h.pop()
        else:break
    h.append(k)
extra=[0]
for a,b in zip(h,h[1:]):extra+=best(a,b)[1:]
free=best(0,len(K)-1)
loss=lambda c:sum(cost(K[a],K[b]) for a,b in zip(c,c[1:]))
def part(c,z=.9):
    t=0
    for a,b in zip(c,c[1:]):
        p,q=K[a],K[b]; u=min(q[0],z)
        if u>p[0]:m=(q[1]-p[1])/n/(q[0]-p[0]); t+=m*m*(u-p[0])-2*m*(u*u-p[0]**2)+4/3*(u**3-p[0]**3)
    return t
print([round(part(c),4) for c in(h,extra,free)])
nz=lambda c:sum(((K[b][1]-K[a][1])/n-(K[b][0]**2-K[a][0]**2))**2/(K[b][0]-K[a][0]) for a,b in zip(c,c[1:]))
for c in(h,extra,free):print(len(c)-1,round(loss(c),4),round(nz(c),4))
INK,MUT,GRID,BL,OR="#0b0b0b","#52514e","#e1e0d9","#2a78d6","#eb6834"
W,H=1240,920; pw,ph=510,270; o=[]
T=lambda x,y,s,z=15,c=MUT,e="":o.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{z}" fill="{c}" {e}>{s}</text>')
def poly(p,c,w,d=""):o.append(f'<polyline fill="none" stroke="{c}" stroke-width="{w}" stroke-linejoin="round" {d} points="'+" ".join(f"{a:.1f},{b:.1f}" for a,b in p)+'"/>')
def dot(x,y,c):o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5" fill="{c}" stroke="#fcfcfb" stroke-width="1.5"/>')
B='font-weight="600"'
T(70,42,"The string&#8217;s cuts against the best cuts",25,INK,B); T(70,68,f"Simulated sample, n = {n}, density f(x) = 2x. The best cuts use the true f.",16)
for x,c,l,d in((70,"#898781","noise: observed share minus predicted share",""),(425,INK,"density f",'stroke-dasharray="6 4"'),(560,BL,"histogram","")):
    o.append(f'<line x1="{x}" x2="{x+24}" y1="91" y2="91" stroke="{c}" stroke-width="2.5" {d}/>'); T(x+32,96,l,14)
dot(705,91,BL);T(717,96,"string's cut",14);dot(845,91,OR);T(857,96,"best cut",14)
lo,hi=-.13,.09
for k,(c,t,s) in enumerate(((h,"The string","Cuts at low points of the noise. No extra cut can help"),(free,"Best cuts from scratch","Cuts sit at nearly equal noise levels"))):
    x0=80+k*600; y0=185; y1=560; fx=lambda x:x0+x*pw
    fy=lambda y:y0+(hi-y)/(hi-lo)*ph; gy=lambda y:y1+ph-min(y,3.5)/3.5*ph
    T(x0,y0-36,t,18,INK,B); T(x0,y0-14,s)
    for v in(-.1,-.05,0,.05):
        o.append(f'<line x1="{x0}" x2="{x0+pw}" y1="{fy(v):.1f}" y2="{fy(v):.1f}" stroke="{GRID}"/>');T(x0-8,fy(v)+5,f"{v:g}",13,MUT,'text-anchor="end"')
    T(x0,y1-22,f"{len(c)-1} bins, squared error on [0, 0.9]: {part(c):.4f}",16,INK)
    for v in range(4):
        o.append(f'<line x1="{x0}" x2="{x0+pw}" y1="{gy(v):.1f}" y2="{gy(v):.1f}" stroke="{GRID}"/>');T(x0-8,gy(v)+5,v,13,MUT,'text-anchor="end"')
    for v in(0,.25,.5,.75,1):T(fx(v),y1+ph+20,f"{v:g}",13,MUT,'text-anchor="middle"');T(fx(v),y0+ph+20,f"{v:g}",13,MUT,'text-anchor="middle"')
    q=[]
    for i in range(n+1):
        a,b=E[i],E[i+1];q+=[(fx(a+(b-a)*t/6),fy(i/n-(a+(b-a)*t/6)**2)) for t in range(7)]
    poly(q,"#898781",1.5)
    for j in c[1:-1]:dot(fx(K[j][0]),fy(K[j][1]/n-K[j][0]**2),BL if j in h and k<1 else OR)
    q=[]
    for a,b in zip(c,c[1:]):v=(K[b][1]-K[a][1])/n/(K[b][0]-K[a][0]);q+=[(fx(K[a][0]),gy(v)),(fx(K[b][0]),gy(v))]
    poly([(fx(0),gy(0)),(fx(1),gy(2))],INK,2,'stroke-dasharray="6 4"');poly(q,BL,2.5)
    if k<1:T(fx(.93),gy(3.25),"end spike cut off",13,MUT,'text-anchor="end"')
T(70,H-28,"The error leaves out the last tenth, where the string has a known spike.",14)
open("w.svg","w").write(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" font-family="Liberation Sans,Arial,sans-serif"><rect width="100%" height="100%" fill="#fcfcfb"/>'+"".join(o)+"</svg>")
