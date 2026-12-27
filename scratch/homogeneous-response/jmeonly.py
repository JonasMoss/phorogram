exec(open('jmequad.py').read().split('\nexec(src)')[0])
src=src.replace('(.0,1),(d,4),(.00001,6)','(1,1),(d,d),(1,1)').replace('np.linspace(20,80,35)','np.linspace(20,80,35),1e5')
exec(src)
for d in (1.55,1.9,2.5,2.543,1.52,1.53,1.54,1.557,1.56,1.57,1.585,1.6,1.7,1.8,2,2.1,2.2,2.3,2.4):opt2(d)
