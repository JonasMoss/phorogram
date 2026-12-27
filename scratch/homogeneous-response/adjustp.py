exec(open('/workspace/testagg.py').read().split('for d,b in [')[0])
for p in [11.6,11.7,11.8,11.9,12]:
 print('price',p)
 for d in [1.5,1.9,2.1,2.2,2.3,2.4,2.5,2.61]:
  res=op.minimize_scalar(lambda b:-cmpare(d,b,p,None,3),bounds=(1.5,3),method='bounded')
  print(d,round(res.x,3),round((1.771-.3405*p+res.fun)/1.34,5),end='; ')
 print()
