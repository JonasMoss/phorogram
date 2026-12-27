exec(open('jme.py').read().split('exec(src)')[0])
src=src.replace('w0,B=x','w0,B,r2,l2=x').replace('S=w@cb@w','''
  sd0=np.sqrt(w@cb@w*6)
  l0=np.array([d,l2])
  l=l2
  ratio=r2
  w=np.array([ratio,1-ratio])
  qa,qb=Q(d,l0[:,None],ls)
  ca,cb=Q(d,l0[:,None],l0)
  S=w@cb@w''').replace('h=1+(Q0-c)/(k*d)','sd=k*sd0; h=1+(Q0-c)/(k*d)').replace('.04,.57','.04,.75,4,.57').replace('(.35,.95)','(.0,1),(d,15),(.35,.95)')
exec(src)
for d in (1.55,1.9,2.5,2.543,1.52,1.53,1.54,1.557,1.56,1.57,1.585,1.6,1.7,1.8,2,2.1,2.2,2.3,2.4):opt2(d)
