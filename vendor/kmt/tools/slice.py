"""Cut the import closure of a theorem to the declarations it uses.

slice.py FORMAL_PAPERS TAUCETI used.tsv OUT [ADDITIONAL_MODULE ...]

used.tsv comes from Used.lean. A module without a used declaration is dropped,
and its imports are passed on to the modules that import it. Module docstrings
are left out, because they describe the full files."""
import re,os,sys,collections
P,T,used_f,out=sys.argv[1:5]
IMP=re.compile(r'^(public\s+)?(meta\s+)?import\s+(all\s+)?(\S+)\s*$')
root=lambda m:{'PaperLib':P,'TauCeti':T}[m.split('.')[0]]
own=lambda m:m.split('.')[0] in('PaperLib','TauCeti')
def text(m): return open(os.path.join(root(m),m.replace('.','/')+'.lean')).read()
used=collections.defaultdict(set)
for l in open(used_f):
    m,a,b,n=l.rstrip('\n').split('\t')
    if int(a): used[m].add(int(a))
DECL=re.compile(r'^(?:@\[[^\n]*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec|unsafe|partial|scoped|local|meta)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive|alias|irreducible_def|opaque|example|deprecate)\b')
def comments(lines):
    """for each line, is its start inside a block comment"""
    d=0; r=[]
    for l in lines:
        r.append(d>0); i=0
        while i<len(l):
            if l.startswith('/-',i): d+=1; i+=2
            elif d and l.startswith('-/',i): d-=1; i+=2
            elif not d and l.startswith('--',i): break
            else: i+=1
    return r
def split(m):
    L=text(m).split('\n'); inc=comments(L)
    hdr=[];imps=[];k=0
    while k<len(L):
        l=L[k]
        if inc[k] or l.startswith('/-') and not l.startswith('/-!') and not l.startswith('/--') or not l.strip() or l.strip()=='module' or IMP.match(l) or l.startswith('--'):
            g=None if inc[k] else IMP.match(l)
            if g: imps.append((bool(g[1]),bool(g[2]),bool(g[3]),g[4]))
            elif l.strip()!='module': hdr.append(l)
            k+=1
        else: break
    # chunks: begin at column-zero lines outside comments; prefixes glue to the next
    ch=[];cur=None;glue=False
    for i in range(k,len(L)):
        l=L[i]
        start=(not inc[i]) and l[:1].strip()!='' and not re.match(r'^(where|termination_by|decreasing_by|\||\)|\]|\}|⟩|:=|by\b|end\s*$^)',l) 
        if start and not glue:
            cur=[i,i]; ch.append(cur)
        elif cur: cur[1]=i
        if start or glue:
            t=l.rstrip()
            if l.startswith('/--') or (glue and inc[i]): glue=True
            elif l.startswith('--'): glue=True
            elif l.startswith('@[') and not DECL.match(l): glue=True
            elif t.endswith(' in') and re.match(r'^(omit|include|open|set_option|variable|attribute)\b',l): glue=True
            elif not l.strip(): pass
            else: glue=False
    return hdr,imps,[(a+1,b+1,L[a:b+1]) for a,b in ch]
def isdecl(c):
    # strip leading docs, attributes, "... in" lines
    t='\n'.join(c)
    while True:
        t0=t; t=t.lstrip()
        if t.startswith('/-') and not t.startswith('/-!'):
            d=0;i=0
            while True:
                if t.startswith('/-',i): d+=1;i+=2
                elif t.startswith('-/',i):
                    d-=1;i+=2
                    if d==0: break
                else: i+=1
            t=t[i:]
        g=re.match(r'^(omit|include|open|set_option|variable)\b[^\n]*(\n\s+[^\n]*)*? in\n',t)
        if g: t=t[g.end():]
        if t.startswith('@['):
            d=0
            for i,x in enumerate(t):
                if x=='[': d+=1
                if x==']':
                    d-=1
                    if d==0: break
            t=t[i+1:]
        if t.startswith('--'): t=t[t.find('\n')+1:] if '\n' in t else ''
        if t==t0: break
    return bool(DECL.match(t)),t
closure=[];st=['PaperLib.Probability.Concentration.TusnadyDyadicCoupling']+sys.argv[5:];seen=set()
data={}
while st:
    m=st.pop()
    if m in seen: continue
    seen.add(m); data[m]=split(m); st+=[x[3] for x in data[m][1] if own(x[3])]
kept={m for m in seen if used.get(m)}
def expand(m,pub,vis,acc):
    for p,me,al,x in data[m][1]:
        if vis is not None and not p: continue
        q=p if vis is None else (vis and p)
        if own(x) and x not in kept: expand(x,None,q,acc)
        else: acc[(me,al if vis is None else False,x)]=acc.get((me,al if vis is None else False,x),False) or q
os.makedirs(out)  # fails if it exists
tot=collections.Counter(); man=[]
unmatched=[]
for m in sorted(kept):
    hdr,imps,ch=data[m]; acc={}; expand(m,None,None,acc)
    o=[]; hit=set(); nd=kd=0
    for a,b,c in ch:
        if c[0].startswith('/-!'): continue
        d,t=isdecl(c); u={x for x in used[m] if a<=x<=b}; hit|=u
        if d:
            nd+=1
            if not u: continue
            kd+=1
        while c and not c[-1].strip(): c=c[:-1]
        o.append('\n'.join(c))
    unmatched+=[(m,x) for x in used[m]-hit]
    # drop sections that became empty
    ch2=True
    while ch2:
        ch2=False
        for i in range(len(o)-1):
            j=i+1
            while j<len(o) and re.match(r'^(variable|open|universe|local notation|set_option|attribute \[local)',o[j]): j+=1
            if re.match(r'^(noncomputable |public |@\[expose\] )*section\b',o[i]) and j<len(o) and re.match(r'^end\b',o[j]) and '@[expose]' not in o[i] and 'public' not in o[i]:
                del o[i:j+1]; ch2=True; break
    h='\n'.join(hdr).strip()
    up='google-deepmind/formal-papers' if m.startswith('PaperLib') else 'TauCetiProject/TauCeti'
    if 'Apache' not in h: h='/-\nReleased under Apache 2.0 license as described in the file LICENSE.\n-/'
    h+=f'\n/- Modified: excerpt of {up}, {m.replace(".","/")}.lean, reduced to the\ndeclarations needed here. See vendor/kmt/README.md. -/'
    il=[]
    for (me,al,x),p in sorted(acc.items(),key=lambda z:(not z[1],z[0][2])):
        il.append(('public ' if p else '')+('meta ' if me else '')+'import '+('all ' if al else '')+x)
    t=h+'\nmodule\n\n'+'\n'.join(il)+'\n\n'+'\n\n'.join(o)+'\n'
    f=os.path.join(out,m.replace('.','/')+'.lean'); os.makedirs(os.path.dirname(f),exist_ok=True); open(f,'w').write(t)
    tot[m.split('.')[0]]+=t.count('\n'); man.append((m,kd,nd,t.count('\n')))
print(len(kept),'modules of',len(seen),dict(tot),'decl chunks kept',sum(x[1] for x in man),'of',sum(x[2] for x in man),'unmatched',unmatched[:10])
open(out+'/manifest.tsv','w').write(''.join('%s\t%d\t%d\t%d\n'%x for x in man))
