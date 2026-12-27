from pathlib import Path
p=Path('oracle/notes/brownian-constant.md')
s=p.read_text()
s=s.replace("""    0.11297 < C < 0.32509 .

See section 3a for the analytic bounds (Paper, refereed by two AI agents). Sections 2
and 3 give simpler, weaker bounds. A different upper bound using one
extra split is in [parabolic-excursions.md](parabolic-excursions.md).""","""    0.11511 < C < 0.280 .

The lower bound is **Paper** (section 3a). The upper bound is
**Computer-assisted** (section 3b). Two AI agents [refereed both](../reviews/histogram-constants.md).
No human has read this. Section 3a also gives an analytic upper bound.
Sections 2 and 3 give simpler bounds. A construction with one extra
split is in [parabolic-excursions.md](parabolic-excursions.md).""")
s=s.replace("The analytic bounds above require no simulation.","Neither endpoint above uses simulation.")
s=s.replace("is the square of an exponential of rate $4H$, with mean square $1/(8H^2)$.", "is the square of an exponential of rate $4H$, so its expectation is $1/(8H^2)$.")
s=s.replace("$C<0.280$. Written by an AI agent.","$C<0.280$. Two AI agents [refereed this section independently](../reviews/histogram-constants.md).")
s=s.replace("In particular the measure already has mass one. It is the law seen from a typical time.", "The measure has mass one, and conditional on the duration and rescaled excursion the observation time is uniform in the gap.")
s=s.replace("impose positivity on nested finite grids","impose positivity on nested finite grids").replace("Convex constraints follow by smooth convex penalties.", "Use grids and weights symmetric under time reversal to preserve centering. Convex constraints follow by smooth convex penalties.")
s=s.replace("In (2) the second estimate makes the conditional mean square at most $1/4$ at every length.",r"After averaging (2) over excursions at fixed length, the second estimate gives $\mathbb E(\bar U^2\mid L=t)\le1/4$.")
s=s.replace("by stationarity and averaging within each gap","by the uniform observation time in (1)")
s=s.replace("only in the subtractions. Run","only in the subtractions. Near zero it uses $a(x)\\le1/4$ in (4). Run")
s=s.replace("$C<0.280$.\n\n\n## 4.","$C<0.280$.\n\n## 4.")
p.write_text(s)
p=Path('oracle/sim/constc/excursion.py')
s=p.read_text().replace('    assert c < arb("0.28")','    assert b < arb("0.066611")\n    assert q < arb("0.220747")\n    assert c < arb("0.280")')
p.write_text(s)
p=Path('oracle/entries/oracle-loss.md')
s=p.read_text().replace('| $0.11511<C<0.32509$ | Paper, refereed by two AI agents ([smoothing bounds, section 3a](../notes/brownian-constant.md)) |',"""| $0.11511<C<0.32509$ | Paper. [Smoothing bounds, section 3a](../notes/brownian-constant.md), refereed by two AI agents |
| $C<0.280$ | Computer-assisted. [Excursion calculation, section 3b](../notes/brownian-constant.md), refereed by two AI agents |""")
p.write_text(s)
p=Path('oracle/notes/parabolic-excursions.md')
p.write_bytes(p.read_bytes().replace(b'the Brownian note, section 3a]',b'the Brownian note, sections 3a and 3b]'))
p=Path('CONSOLIDATION.md')
p.write_text(p.read_text().replace('[Smoothing bounds for $C$](oracle/notes/brownian-constant.md) (Paper, refereed by two AI agents).','[Smoothing bounds (Paper) and excursion upper bound (Computer-assisted) for $C$](oracle/notes/brownian-constant.md), refereed by two AI agents.'))
p=Path('oracle/reviews/histogram-constants.md')
s=p.read_text().replace('The following reports are edited for length.', 'The last section gives their independent follow-up reviews of the stronger bounds. The reports are edited for length.')
p.write_text(s.rstrip()+r"""

## Follow-up on the two improvements

### Referee A

**Accept.** In section 3a each cross-pair uses independent sides, so its minimum has expectation $1/(8H^2)$. The two minima need not be independent. The subtraction gives $121/(56a)$ and the optimized lower bound $(189/123904)^{1/3}=0.1151132968\ldots$. I reran `bound.py` and independently verified $c>0.00965$.

**Accept, computer-assisted.** In section 3b the stable linear system has covariance $I/4$ at zero. Time reversal with a sign change of $U$ preserves its law. The two stopped Girsanov factors cancel the initial density's exponent. The dependence in the exponent on the endpoint mean $m$ reduces to
$$
 -2m^2-\tfrac t2(m+t^{3/2}D)^2.
$$
Completing the square gives (1) and (2). The first-passage product integrates to $1/(2\sqrt{2\pi}\,t^{3/2})$. The split location is uniform, giving both the factor $t$ and the persistence identity.

Finite-dimensional Brascamp–Lieb applies to the scalar positive bridge with the remaining log-concave tilt. Use symmetric grids and weights for centering. The covariance bounds give $1/720$ and $1/(24t^2)$. I verified the Poincaré estimate, norm covariance inequality, Jensen cancellation, variational estimate, root count and persistence tail. The area transform agrees with [Janson, equation (80)](https://arxiv.org/pdf/0704.2289#page=15).

`excursion.py` gave upper endpoints $0.066610467493$, $0.220746778796$ and $0.279819733697$ rounded up. Independent high-precision quadrature gave about $0.06642946$, $0.22073950$ and $0.27955990$ for the three bounds before outward rounding. I relied on Arb's interval and Airy-zero routines.

### Referee B

**Pass.** The overlap subtraction in section 3a gives the stated coefficient $121/(56a)$, optimizer and $C^3\ge189/123904$. I ran `bound.py` and confirmed $C>0.11511$ and $c>0.00965$.

**Pass, computer-assisted.** For section 3b the stationary system, time reversal, stopped likelihood and Gaussian integration are correct. Both signs, the position in the gap, the first-passage laws and the endpoint average give the prefactor
$$
 \frac4\pi\,t\,\frac1{2\sqrt{2\pi}\,t^{3/2}}\sqrt{\frac{2\pi}{4+t}}
 =\frac1{\pi\sqrt t\sqrt{1+t/4}}.
$$
This is already the law at a typical time. The squared denominator in (2) is correct. The scalar positive-bridge approximation justifies Brascamp–Lieb. Preserve centering by choosing reflection-symmetric grids and weights. I checked the tilted three-dimensional representation, Gaussian correlation bound, antiperiodic Poincaré inequality and Jensen step in (4). The variational bound in (5), Airy normalization, root count, tail and all three substitutions check out. Each omitted cell subtracts a nonnegative quantity.

I ran `excursion.py` with python-flint 0.9.0 and reproduced the three upper endpoints. This relies on the cited excursion area transform and Arb's interval operations. Add assertions for the two intermediate bounds.
""")
p=Path('oracle/ledger.tsv')
s=p.read_text()
name='oracle/sim/constc/excursion.py'
if name not in s:
    pos=s.index('oracle-loss\tkeep\toracle/sim/constc/ranges.cpp')
    s=s[:pos]+'oracle-loss\tkeep\t'+name+'\t'+str(len(Path(name).read_text().split()))+'\t0\n'+s[pos:]
p.write_text(s)

