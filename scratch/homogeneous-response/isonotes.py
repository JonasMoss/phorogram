from pathlib import Path
p=Path("oracle/notes/homogeneous-gap.md")
s=p.read_text()
intro=Path('/workspace/midarea-capped.md').read_text().strip()
intro=intro.replace('No human has read this.', 'An independent AI agent checked the proof. No human has read this.')
intro=intro.replace('This is bounded in mean independently of $L$ by Cauchy–Schwarz. To see this, $S\'_+(0)$ has the law of $-T_0$:',r'''This is bounded in mean independently of $L$ by Cauchy–Schwarz.
Indeed $S'_+(0)$ has the law of $-T_0$ since''')
intro=intro.replace('by §7. The heights',r'''by §7. Reflection gives the same second moment for the left
derivative. The heights''')
intro=intro.replace('increases. Thus conditional stochastic domination',r'''increases. Indeed on the unclipped part,
$4(r-Y)/3-2u(q+u/3)/3\ge 2(q+u/3)(q-2u/3)/3\ge0$.
Thus conditional stochastic domination''')
intro=intro.replace('The heights $e$ are stationary, have mean', 'The heights $e$ are stationary, have mean')
intro=intro.replace('a parabola tangent at the location in question.',r'''a parabola tangent at the location in question. The latter has
exponential tails by bounding the parabola below by $|x|$ minus
a constant in local coordinates.''')
intro=intro.replace(r'No human has read this.\n\nAt most','No human has read this.\n\nAt most')
projection=Path('/workspace/midprojection.md').read_text().strip()
key='## 9. Moving the search window with the cut'
s=s.replace(key, intro+'\n\n'+projection+'\n\n'+key)
split=Path('/workspace/midscore-proof.md').read_text().strip().replace('**Conditioning on the midpoint.** For a further lower bound in (8),','''### Conditioning on the bridge midpoint

**Computer-assisted.** At zero price $1.16P(1.16,0)\\ge2.407$.
Use $\\theta=0.87$. An independent AI agent reviewed the argument
and the implementation. No human has read this.

For a further lower bound in (8),''')
split=split.replace('at their mean and reflecting.', 'at their mean rounded towards zero and reflecting.')
split=split.replace('The C++ code uses signed integers up to 128 bits with\noverflow detection enabled.', 'The Python driver compiles the C++ code with g++ and enables\nundefined behaviour checks, including signed integer overflow.\nThe largest integer type used in C++ has 128 bits.')
summary=Path('/workspace/iso-summary.md').read_text().strip()
key='## 11. Dilating the selected partition'
s=s.replace(key, split+'\n\n'+summary+'\n\n'+key)
s=s.replace('The third row gives the [uniform bound in §11](#a-lower-bound-inside-the-unresolved-region).','The third row gives the [uniform bound in §11](#a-lower-bound-inside-the-unresolved-region).')
s=s.replace('| 1.645 | 2.7786 | 0.60 | 4 |','| 1.585 | 2.736 | 0.805 | 8 |')
s=s.replace(r'''At zero price the [score derivative](#zero-price-and-the-score-derivative)
leaves $1.12<\delta<2.543$ for a pointwise failure. A minimum at
or below $r_*$ must have $1.125<\delta<2.543$.''',r'''At zero price the [isotonic comparison](#isotonic-comparison-at-low-prices)
leaves $1.16<\delta<2.543$ for a pointwise failure. The
[jump bound](bin-response.md#7-a-lag-shorter-than-every-bin) gives
$R>0.636$ from $\delta=1.9$ at every price.''')
s=s.replace(r'''[signed bridge and score derivative](#zero-price-and-the-score-derivative)
give $R>0.826$ through $\delta=1.12$.''',r'''[isotonic comparison and score derivative](#isotonic-comparison-at-low-prices)
give $R>0.826$ through $\delta=1.16$.''')
s=s.replace(r'''| 0 | 0.5633 | 1.645 | 0.77 | 1.216 | 0.92 |''',r'''| 0 | 0.5752 | 1.585 | — | — | — |''')
s=s.replace('0.5633','0.5752').replace('1.31\\,C','1.339\\,C').replace('over $1.31$','over $1.339$')
i=s.index('at $d=1.645$. Its margin')
j=s.index('Multiply the noise filter',i)
s=s[:i]+r'''at $d=1.585$ with $\alpha=2.736>3dr$. As in the price test,
the score drops by at most $\lambda/d$ per length when this same
competitor is used at price $\lambda$.

For $\delta\ge d$ in the first row the
[jump bound](bin-response.md#7-a-lag-shorter-than-every-bin)
gives the result at every price. For the other rows use the
[triangular response and endpoint ramps](bin-response.md#1-a-triangular-kernel-and-the-unused-length)
with reference width $d$. '''+s[j:]
s=s.replace('The right side exceeds $r$ in each row by the same checker, with','The right side exceeds $r$ in each remaining row by the same checker, with')
p.write_text(s)
