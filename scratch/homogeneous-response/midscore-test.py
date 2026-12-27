from pathlib import Path
__file__='/workspace/phorogram/oracle/sim/homogeneous/check-half-bridge.py'
exec(Path("/workspace/midscore-check.py").read_text().split("with TemporaryDirectory")[0])
for width, alpha, data in tests:
    source,w = tables(Q(width), Q(alpha), data)
    print('Match',width,source==Path('/workspace/midscore.in').read_text())
    Path('/workspace/midscore'+width+'.in').write_text(source)
