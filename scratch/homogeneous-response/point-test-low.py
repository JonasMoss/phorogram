from pathlib import Path
path=Path("/workspace/phorogram/oracle/sim/homogeneous/check-bin-response.py")
exec(path.read_text().split('# Homogeneous-gap §10. Test')[0])
for d in map(Q,['1.59','1.595','1.6','1.605','1.61','1.615','1.62','1.625']):
 for v in map(Q,['.5504','.551','.552','.553']):
    m=bellman_bound(actions,I(d**3).sqrt(),I(0),I(3*d*v))
    print("score test",float(d),float(v),float(m), flush=True)
