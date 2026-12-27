exec(open('/workspace/zopt2.py').read().split('if __name__')[0])
for rho in [.985,.995,.999]:
 par=[rho,0,0,0,*[.97-.64*x**4 for x in np.linspace(0,1,13)]]
 res=so.minimize(lambda p:test(p,2.546),par,bounds=[(rho,rho)]+[(0,0)]*3+[(0,1)]*(len(par)-4),tol=1e-7)
 print(res.x);test(res.x,2.546,True)
