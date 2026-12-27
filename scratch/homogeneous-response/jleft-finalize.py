from pathlib import Path
s=Path('/workspace/jleft-isotonic.py').read_text()
s=s.replace('''    ("1.05", "1.09", "2.331", ".09", ".08"),
    ("1.09", "1.12", "2.3664", ".055", ".045"),
    ("1.12", "1.14", "2.378", ".012", ".005"),''','''    ("1.05", "1.09", "2.331", ".105", ".095"),
    ("1.09", "1.12", "2.3664", ".07", ".065"),
    ("1.12", "1.14", "2.378", ".03", ".025"),
    ("1.14", "1.16", "2.407", ".016", ".01"),''')
s=s.replace('backwards from 1.16','backwards from 1.17').replace('Q("1.16"), Q("2.407"), Q(".2")','Q("1.17"), Q("2.415"), Q(".15")')
s=s.replace('range(224,232)','range(464,468)').replace('Q(i,200), Q(i+1,200)','Q(i,400), Q(i+1,400)')
Path('/workspace/jleft-test.py').write_text(s)
s=s.replace(repr('/workspace/phorogram/oracle/sim/homogeneous/check-area.py'),'str(Path(__file__).with_name("check-area.py"))')
Path('/workspace/jleft-final.py').write_text(s)
