from pathlib import Path
src=Path('/workspace/phorogram/oracle/sim/homogeneous/check-signed-bridge.py')
txt=src.read_text()
txt=txt.replace("def action(z, s, b, cells, t, alpha, w, slopes, ga):","def action(z, s, b, cells, t, alpha, w, slopes, ga, c):")
txt=txt.replace("+vx+((z-x)*(z-x)+p)/2","+(c+Q(1,2))*vx+c*((z-x)*(z-x)+p)")
txt=txt.replace('first = (s*(z+t+beta-x*inv)-low)/(1+inv)','first = (s*(2*c*z+t+beta-x*inv)-(c+Q(1,2))*low)/(1+inv)')
txt=txt.replace('second = s*(2*t+beta-z)+2*b-low','second = s*(2*t+beta-z)+(1+2*c)*b-(c+Q(1,2))*low')
txt=txt.replace('lower(a-Q(1,2), d, f)','lower(a-c, d, f)')
txt=txt.replace('def certify(cells, width, alpha, price, data, grid):','def certify(cells, width, alpha, price, data, grid, c=Q(1,2)):')
txt=txt.replace("left = lower(I('.5'), t, z*z/2+q-t*t/12-alpha)","left = lower(I(1-c), t, c*z*z+q-t*t/12-alpha)")
txt=txt.replace("right = lower(I(0), z+2*t, z*z/2+tail+Q(1,2)-t*t*2/3-2*alpha)","right = lower(I(Q(1,2)-c), z+2*t, z*z/2+tail+c-t*t*2/3-2*alpha)")
txt=txt.replace('cells[b], t, alpha, w, slopes, ga))','cells[b], t, alpha, w, slopes, ga, c))')
txt=txt.replace('        assert a > 0\n        point = -b/(2*a)','''        if a <= 0:
            assert 0 < i < 2*center-1
            margins.append(min(a*pt*pt+b*pt+c for pt in (l,r)))
            continue
        point = -b/(2*a)''')
Path('/workspace/zsigned.py').write_text(txt)

