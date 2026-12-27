from pathlib import Path
p=Path('/workspace/phorogram/oracle/sim/homogeneous/check-isotonic.py')
s=p.read_text().replace('str(Path(__file__).with_name("check-area.py"))',repr(str(p.with_name("check-area.py"))))
s=s[:s.index('displacement, inner')]+open('/workspace/jleft-fragment.py').read()+s[s.index('@lru_cache(None)\ndef tail_cost'):]
s=s.replace('(area["spacing"](a), projection(a), tail/a, boundary)','(*directed(a), tail/a, boundary)')
Path('/workspace/jleft-isotonic.py').write_text(s)
