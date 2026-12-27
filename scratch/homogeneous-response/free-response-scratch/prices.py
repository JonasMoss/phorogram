from bridge import *
d=Q('2.78')
for p in ['8.4','8.36','8.35','8.3','8.2','8.1','8','7.9','7.8','7.7','7.6','7.5','7.4','7.3','7.2','7.1','7','6.9','6.8']:
 p=Q(p)
 margin=lambda s: float(bellman_bound(actions,I(d**3).sqrt(),I(p),I(d*(Q('1.824')-Q('.352')*p-s))))
 print(float(p),margin(0),margin((Q('8.35')-p)/11))
