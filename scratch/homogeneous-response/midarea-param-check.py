from pathlib import Path
__file__='/workspace/phorogram/oracle/sim/homogeneous/check-half-bridge.py'
driver=Path('midscore-check.py').read_text().split('with TemporaryDirectory()')[0]
exec(driver)
width, alpha, data = tests[0]
raw,w = tables(Q(width),Q(alpha),data)
assert raw == Path('midscore.in').read_text()
print('Ordered tables match')
