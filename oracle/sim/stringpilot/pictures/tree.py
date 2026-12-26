# Writes an SVG (v.svg or w.svg), the source of notes/adaptive-splitting-tree.png
import random
random.seed(8); n=60; X=sorted(random.random()**.5 for _ in range(n))
P=[(0,0)]+[(x,i/n) for i,x in enumerate(X)]+[(1,1)]   # lower corners of the step function
def rounds():
    cuts=[0,len(P)-1]; out=[(list(cuts),[])]
    while 1:
        new=[]
        for a,b in zip(cuts,cuts[1:]):
            f=lambda i:P[i][1]-P[a][1]-(P[b][1]-P[a][1])*(P[i][0]-P[a][0])/(P[b][0]-P[a][0])
            if b-a>1:
                c=min(range(a+1,b),key=f)
                if f(c)<-1e-12:new.append(c)
        out[-1]=(list(cuts),new)
        if not new:return out
        cuts=sorted(cuts+new); out.append((list(cuts),[]))
R=rounds()
h=[]                                                  # convex minorant, independently
for i,p in enumerate(P):
    while len(h)>1 and (P[h[-1]][1]-P[h[-2]][1])*(p[0]-P[h[-1]][0])>=(p[1]-P[h[-1]][1])*(P[h[-1]][0]-P[h[-2]][0]):h.pop()
    h.append(i)
assert h==R[-1][0]; print("rounds",[len(r[0])-1 for r in R])
INK,MUT,GRID,BL,OR="#0b0b0b","#52514e","#e1e0d9","#2a78d6","#eb6834"
W,H=1180,1030; pw,ph=480,330; o=[]
T=lambda x,y,s,z=15,c=MUT,e="":o.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{z}" fill="{c}" {e}>{s}</text>')
def panel(k,title,sub,ymax,lab):
    x0=70+(k%2)*570; y0=182+(k//2)*445
    fx=lambda x:x0+x*pw; fy=lambda y:y0+ph-y/ymax*ph
    T(x0,y0-34,title,18,INK,'font-weight="600"'); T(x0,y0-13,sub)
    for t in range(5):
        v=ymax*t/4; o.append(f'<line x1="{x0}" x2="{x0+pw}" y1="{fy(v):.1f}" y2="{fy(v):.1f}" stroke="{GRID}"/>')
        T(x0-8,fy(v)+5,f"{v:g}",13,MUT,'text-anchor="end"')
        T(fx(t/4),y0+ph+20,f"{t/4:g}",13,MUT,'text-anchor="middle"')
    return fx,fy
def poly(pts,c,w,d=""):o.append(f'<polyline fill="none" stroke="{c}" stroke-width="{w}" stroke-linejoin="round" {d} points="'+" ".join(f"{a:.1f},{b:.1f}" for a,b in pts)+'"/>')
def data(fx,fy):
    s=[(0,0)]
    for i,x in enumerate(X): s+=[(x,i/n),(x,(i+1)/n)]
    poly([(fx(a),fy(b)) for a,b in s+[(1,1)]],"#898781",1.5)
def dot(x,y,c):o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5.5" fill="{c}" stroke="#fcfcfb" stroke-width="2"/>')
T(70,42,"The taut string as a greedy tree",25,INK,'font-weight="600"')
T(70,68,f"Simulated sample, n = {n}, from the density f(x) = 2x",16)
y=92;
for x,c,l,d in((70,"#898781","data: share of points below x",""),(330,BL,"straight pieces = bins",""),(545,OR,"next cut = furthest below the straight piece",""),(905,INK,"true density f",'stroke-dasharray="6 4"')):
    if c==OR:
        dot(x+12,y-5,c)
    else:o.append(f'<line x1="{x}" x2="{x+24}" y1="{y-5}" y2="{y-5}" stroke="{c}" stroke-width="2.5" {d}/>')
    T(x+32,y,l,14)
for k,(r,t,s) in enumerate(((0,"1. Start with one bin","Cut where the data sag furthest below the line"),(1,"2. Do the same in both parts","Each bin has its own line and its own lowest point"),(len(R)-1,"3. Stop when nothing is below a line",f"{len(R[-1][0])-1} bins, exactly the string"))):
    fx,fy=panel(k,t,s,1,0); data(fx,fy); c,new=R[r]
    poly([(fx(P[i][0]),fy(P[i][1])) for i in c],BL,2.5)
    for i in new:
        a=max(j for j in c if j<i);b=min(j for j in c if j>i);q=P[a][1]+(P[b][1]-P[a][1])*(P[i][0]-P[a][0])/(P[b][0]-P[a][0])
        o.append(f'<line x1="{fx(P[i][0]):.1f}" x2="{fx(P[i][0]):.1f}" y1="{fy(q):.1f}" y2="{fy(P[i][1]):.1f}" stroke="{OR}" stroke-width="2"/>'); dot(fx(P[i][0]),fy(P[i][1]),OR)
    for i in c[1:-1]:dot(fx(P[i][0]),fy(P[i][1]),BL)
c=R[-1][0]; sl=[(P[a][0],P[b][0],(P[b][1]-P[a][1])/(P[b][0]-P[a][0])) for a,b in zip(c,c[1:])]; print(sl)
ym=4 if max(s[2] for s in sl)>2.4 else 2.4
fx,fy=panel(3,"4. The slopes are the histogram","Steeper piece = more data there = taller bin",ym,0)
q=[]
for a,b,s in sl:q+=[(fx(a),fy(min(s,ym))),(fx(b),fy(min(s,ym)))]
poly([(fx(0),fy(0)),(fx(1),fy(2))],INK,2,'stroke-dasharray="6 4"'); poly(q,BL,2.5)
T(fx(.965),fy(3.62),"cut off here: the last tiny bins",14,MUT,'text-anchor="end"'); T(fx(.965),fy(3.38),f"reach {sl[-1][2]:.0f}, a known problem at the end",14,MUT,'text-anchor="end"')
open("v.svg","w").write(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" font-family="Liberation Sans,Arial,sans-serif"><rect width="100%" height="100%" fill="#fcfcfb"/>'+"".join(o)+"</svg>")
