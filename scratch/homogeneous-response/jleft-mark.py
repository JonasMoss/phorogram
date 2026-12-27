from pathlib import Path
t=Path('oracle/notes/homogeneous-gap.md').read_text()
t=t[t.index('### Isotonic comparison at low prices'):t.index('**Reproduction.** In the [simulation directory]',t.index('### Isotonic comparison at low prices'))]
t=t.replace('0.826','0.828').replace('1.16$. More','1.17$. More')
t=t.replace('1.14 | 1.16 |\n|:--|--:|--:|--:|--:|\n| Largest price | 0.09 | 0.055 | 0.012 | 0 |','1.14 | 1.16 | 1.17 |\n|:--|--:|--:|--:|--:|--:|\n| Largest price | 0.105 | 0.07 | 0.03 | 0.016 | 0 |')
t=t.replace('Use the following rows with equal subdivisions of the indicated\nintervals.','Use four equal subdivisions of each indicated interval.\n').replace('first three','first four').replace('those three','those four').replace('0.08,0.045,0.005','0.095,0.065,0.025,0.01')
t=t[:t.index('| Interval |')]+r"""| Interval | $D$ | $\alpha$ | $p$ | $K$ | $c$ |
|:--|--:|--:|--:|--:|--:|
| $[1.05,1.09]$ | 1.09 | 2.331 | 0.105 | 1.329 | 0 |
| $[1.09,1.12]$ | 1.12 | 2.3664 | 0.07 | 1.329 | 0 |
| $[1.12,1.14]$ | 1.14 | 2.378 | 0.03 | 1.2868 | 0 |
| $[1.14,1.16]$ | 1.16 | 2.407 | 0.016 | 1.2868 | 0 |
| $[1.16,1.17]$ | 1.17 | 2.415 | 0 | 1.2868 | 0.15 |

The [signed bridge](../sim/homogeneous/check-signed-bridge.py)
uses $\theta=0.84$, eight trials and normal cells of width $1/6$
at $1.14$. The [two half-windows](../sim/homogeneous/check-half-bridge.py)
give the last two scores. For the last three rows §8 gives
$K=1.329-0.0422$ throughout the range in question.

In the notation of §8 write $C_0(a)$ for the spacing cost from
[three contacts](#the-cost-of-projecting-the-convex-minorant),
$V(a)=(2\rho/a)\sum_{i=1}^{32}C_{i\rho}(a)$ for the projection cost
with $\rho=1/32$, and $U_0=0$. """+t[t.index('The [checker]'):]
t=t.replace('1.329+D(a)','1.329+C_0(a)').replace('slope step $3/4$ and $m=12$ for the projection','slope step $3/4$ for the contacts').replace('of §8\nwith the reduced slope steps for the projection and the same\nexterior survival factors.','of §8.').replace('The preceding zero-price result\ncovers','The stronger $0.83$ bounds\ncover').replace('\n The first four','\nThe first four')
Path('/workspace/jleft-table.md').write_text(t)
