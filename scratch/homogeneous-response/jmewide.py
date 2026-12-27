from pathlib import Path
p=Path('oracle/notes/bin-response.md')
s=p.read_text()
s=s[:s.index('The [rational checker]')]+'''The probabilistic arguments have not been formalised in Lean.

[Section 8](#8-averaging-on-the-jump-plateaux) gives the strict
comparison with $r_*$ from $2.539$ at every price, by averaging
the noise on each interval where the jump stays constant.
[Section 6](#6-inverting-the-unit-average) gives the $0.83$ bound
from $2.56$ at every price. The [rational checker](../sim/homogeneous/check-bin-response.py)
covers §§1–6. Sections 7 and 8 have separate checks below.
'''+s[s.index('[Section 7](#7-a-lag'):]
s=s.replace('With $p=b_j^2$ for $j=d,l_0$, set $x=', 'Locally in the kernel calculation, with $p=b_j^2$ for $j=d,l_0$,\nset $x=')
a=Path('/workspace/jshape-proof.md').read_text().replace('0.8255','0.8256')
a=a.replace(r'and every fixed price $\lambda\ge0$.', r'''and every fixed price $\lambda\ge0$.
An independent AI agent checked the argument and reproduced the
numerical bound. No human has read this.''')
a=a.replace('Use $d=2.539$ as unit of length, with slope $t=d^{3/2}$ and risk per\nlength multiplied by $d$.', r'''Use $d=2.539$ as unit of length. Dividing Brownian increments by
$\sqrt d$ restores standard Brownian noise. Heights are multiplied
by $\sqrt d$, the slope becomes $t=d^{3/2}$, and risk per length
is multiplied by $d$. The unnormalised score and price stay unchanged.
Write $L$ for the rescaled horizon.''')
a=a[:a.index('On a gap of length')]+r'''On a gap of length $s=l-1$ we have $F'=-t-DH$. Use the
[gap calculation](#what-the-two-squares-retain) with unit lag,
signal slope $t$, $q=2.505$, $y=t-q$, $h=4.08$ and $a=h/5$.
'''+a[a.index('Since $DH$'):]
a=a.replace('Write $\\rho=0.99$,', 'On positive frequencies write $\\rho=0.99$,').replace('zero elsewhere. Let','zero outside the band. Extend evenly and omit the constant mode. Let')
a=a.replace('with uniform slack:\n','with uniform slack.\n')
a=a.replace(r' =E\left[r^2+',r' =E\left[\left(r^2+').replace(r'\sqrt S Z\right)^2\right]_+',r'\sqrt S Z\right)^2\right)_+\right]')
a=a.replace('the true','the true')
a=a.replace('arithmetic and uses the two-normal integration of §6 at step $1/64$.',r'''arithmetic. The two-normal integration of §6 at step $1/64$ applies
to $C$ by putting $2T-k=r^2$, taking $J$ for the coefficient of
$X^2$ and writing the negative square as
$-6(c/\sqrt{6(1+z^2)}+\sqrt{S/6} Z)^2$.''')
a=a.replace('degree\n38 cosine series in $P=2-2\\cos(\\omega)$ with the next term as error.',r'''degree
38 cosine series in $P=2-2\cos(\omega)$ with the next term as error.
The sinc evaluations likewise use degree 38 and the next term.
All these latter arguments have absolute value at most $\pi$.''')
a+=r'''Thus if $b_*=q^2/(12a)$, the width-dependent terms left in the
tail exceed $b_*+r^2/6$ since
$$
 2-r^2/6-b_*-(2+36b_*/(25a))/6>0 .
$$
The checker verifies the resulting constant lower bound separately.
'''
p.write_text(s.rstrip()+'\n'+a)
for path in ['oracle/notes/homogeneous-gap.md','oracle/entries/width-and-price.md']:
    p=Path(path)
    s=p.read_text().replace('2.543','2.539').replace('bin-response.md#a-second-square-in-the-odd-projection','bin-response.md#8-averaging-on-the-jump-plateaux')
    s=s.replace('gives $R>0.8255$ from', 'gives $R>0.8256$ from').replace('gives $0.8255>r_*$ from', 'gives $R>0.8256>r_*$ from')
    s=s.replace('the [wide-bin proof]', 'the [jump plateau proof]')
    s=s.replace('and [wide-bin bound]','and [jump plateau bound]')
    p.write_text(s)
