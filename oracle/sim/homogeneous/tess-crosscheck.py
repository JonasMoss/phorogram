"""Compare independent scalar and batched recurrences on two shared inputs."""
from pathlib import Path
import tempfile, subprocess, os, random
root=Path.cwd()
with tempfile.TemporaryDirectory() as tmp:
    os.chdir(tmp)
    Path('bits').write_bytes(random.Random(218301).randbytes(1400000))
    Path('knot-draw.h').write_text((root/'knot-draw.h').read_text().replace('/dev/urandom','bits'))
    def run(source,flags):
        Path('test.cpp').write_bytes((root/source).read_bytes())
        subprocess.run(['g++','-std=c++17','-ffp-contract=off',*flags,'test.cpp','-o','test'],check=True)
        result=subprocess.check_output(['./test','2'],env=dict(os.environ,OMP_NUM_THREADS='1'))
        return list(map(float,result.split()))
    a=run('tess.cpp',['-O3','-march=native','-mprefer-vector-width=512','-fno-math-errno','-fopenmp'])
    b=run('tess-reference.cpp',['-O2','-fno-tree-vectorize'])
    assert len(a)==len(b)==420
    delta=max(abs(x-y) for x,y in zip(a,b))
    print('maximum discrepancy',delta)
    assert delta<1e-9
