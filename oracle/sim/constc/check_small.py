# usage: python3 check_small.py <binary of adapt>. All 2^13 partitions of [0,7] with knots in Z/2, and all levels of a refinement,
# against the output of adapt (cost, bias, noise, kinks, net kinks in the window [3,4] and optimal total cost).
import subprocess,sys,itertools
b=sys.argv[1]; worst=0; cnt=0
for seed in range(1,41):
    out=subprocess.run([b,"1","1","7",str(seed),"1","4","1","2"],capture_output=True,text=True).stdout.split("\n")
    W=[float(x) for x in out[0].split()[1:]]; t=[float(x) for x in out[1].split("|")[0].split()]; tot=float(out[1].split("opt")[1].split()[0])
    n=len(W)-1; h=.5; best=None
    for m in range(1<<(n-1)):
        K=[0]+[i+1 for i in range(n-1) if m>>i&1]+[n]; F=0
        for p,q in zip(K,K[1:]): L=(q-p)*h; F+=L**3/12+(W[q]-W[p])**2/L
        if best is None or F<best[0]: best=(F,K)
    F,K=best; B=Q=tv=0; tr=[0]*13; last=[None]*13; ps=None
    for p,q in zip(K,K[1:]):
        L=(q-p)*h; s=(W[q]-W[p])/L; ov=max(0,min(q*h,4)-max(p*h,3))/L; B+=ov*L**3/12; Q+=ov*s*s*L
        inn=3<=p*h<4
        if ps is not None and inn: tv+=abs(s-ps)
        for e in range(13):
            if L>=2.**-e:
                if last[e] is not None and inn: tr[e]+=abs(s-last[e])
                last[e]=s
        ps=s
    err=max([abs(F-tot),abs(B-t[4]),abs(Q-t[5]),abs(tv-t[7])]+[abs(a-b) for a,b in zip(tr,t[9:22])]); worst=max(worst,err); cnt+=1
print("paths",cnt,"largest difference",worst)
