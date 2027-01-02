# Version 2: kernels and splines

*Release candidate for 2.0, 2 January 2027, by AI agents. Two agents reviewed the plan. @@AUDIT@@ No human has read this.*

**In short.** Version 2 makes the [benchmark](../README.md) useful for kernels and splines as well as histograms. All densities of version 1 stay. New are 79 densities in nine problems, more than half of them with poles, since poles decide which estimators can be good at all. New for all 589 densities are units for smooth estimators, where the one for histograms is the $V_n$ we already have, tags such as $J_s$, and a loss for estimates that are not histograms.

```python
from bench import select, density, units, tags, seed
from loss import loss, Pieces, Function

for r in select('log-poles', version=2):               # without `version` only the rows of version 1
    m = density(r['id']); x = m.sample(1000, seed(m, 1000, 7))
    units(r['id'], 'U3')                               # the least mean loss of cubic splines at the nine n
    loss(m, Pieces(edges, coef))                       # (loss, error, status)
```

## The new problems

| Problem | What moves | Held fixed | Rows | Poles |
|:--|:--|:--|--:|:-:|
| [`order`](cards/order.md) | what cubics gain over lines at $n=10^4$ | $U_n^{(1)}$ at $n=10^4$ | 8 | |
| [`smoothness`](cards/smoothness.md) | $e$ in $(x-x_0)_+^e$, one rough point | $V_n$ at $n=10^4$ | 7 | |
| [`ends`](cards/ends.md) | the slope at the ends, and the order of a zero at one end | nearly all $J_s$, or $U_n^{(1)}$ | 10 | |
| [`one-bandwidth`](cards/one-bandwidth.md) | $F_2$, the price of one bandwidth | $J_2$ | 8 | |
| [`log-poles`](cards/log-poles.md) | $\gamma$ in $(1+\log\frac1x)^\gamma$ | inside: $U_n^{(1)}$ at $n=10^4$ | 8 | yes |
| [`look-alike`](cards/look-alike.md) | the $n$ from which a test can tell a pole from a bounded partner | the density away from the pole | 12 | yes |
| [`two-terms`](cards/two-terms.md) | the second term of a pole | the order $0.3$ of the pole | 6 | yes |
| [`pole-domain`](cards/pole-domain.md) | the order of a pole at an end, with the domain known or not | the density | 8 | yes |
| [`drawn-poles`](cards/drawn-poles.md) | nothing: draws from a stated law | | 12 | yes |

**From version 1**, without new rows, these also serve kernels and splines: [`poles`](../cards/poles.md), [`modes`](../cards/modes.md), [`waves`](../cards/waves.md), [`tails`](../cards/tails.md), [`domain`](../cards/domain.md), [`natural`](../cards/natural.md). Densities with log tails are cut off when sampled, so leave them out of results for kernels.

## The units

> $U_n^{(d)}$ is the least mean loss of a spline of degree $d$ on knots fixed before the data. Each knot is either smooth, so that $d-1$ derivatives are continuous, or a full cut.

| Name | Least mean loss of |
|:--|:--|
| `V` | bins, $V_n=U_n^{(0)}$ |
| `U1`, `U3` | lines and cubics, $U_n^{(1)}$ and $U_n^{(3)}$ |
| `P1`, `P3` | lines and cubics in separate pieces, so every knot is a cut |
| `E1`, `E3` | smooth splines on equal cells. On $\mathbb R$ and $[0,\infty)$ the width is chosen, and on $\mathbb R$ the place is an average |
| `K` | one bandwidth, Gaussian kernel, with reflection at known ends |
| `Kopen` | the same without reflection |

* **Why cuts?** A smooth spline does badly at a jump. With cuts $U_n^{(d)}$ is never above the best separate pieces.
* **Why not only separate pieces?** They need $d+1$ numbers per piece and a smooth spline needs one. In the limit they lose $0.770$ against $0.442$ for lines and $0.731$ against $0.299$ for cubics, so good estimators would often score far below $1$.
* **Limit.** $C_sJ_sn^{-2s/(2s+1)}$ with $s=d+1$ and $C_s=0.826$, $0.442$, $0.299$ for $s=1,2,4$. See the [entry on knots](../../../splines/knots.md). Cubics reach it late.
* **$U_n$ is an upper bound.** The knots are searched, and each number is the exact loss of some spline, whose knots are in [`knots.json`](knots.json). @@SEARCH@@
* **It is a unit and no bound for other methods.** At $n=10^2$ one bandwidth beats both splines by more than 10 percent for @@K2@@ of 589 densities, and at $n=10^4$ for @@K4@@.
* **$K_n$ is not a clean price.** It mixes one bandwidth, a kernel of order 2 and reflection.

**What they show** for the densities of both versions on $[0,1]$, without the uniform one (**Computer-assisted**, geometric means at $n=10^4$):

@@MEANS@@

## Tags

[`tags.tsv`](tags.tsv) has for all 589 densities:

| Tag | Meaning |
|:--|:--|
| `f2` | $\int f^2$ to about 15 digits. Version 1 has seven, which is too few for splines |
| `J2`, `J4` | $J_s=\int f^{2s/(2s+1)}\lvert f^{(s)}\rvert^{2/(2s+1)}$ away from the rough points. Infinite for a pole of order $\frac1{2s+2}$ or more. Empty for endless zigzags |
| `F2`, `F4` | $F_s=\bigl(\int\lvert f^{(s)}\rvert^2\bigr)^{1/(2s+1)}/J_s\ge1$, the price of one bandwidth in the limit. Infinite if $f\notin H^s$ |
| `sobolev` | $s^*$: $f\in H^s$ on its domain if and only if $s<s^*$ |
| `beta`, `logpole` | the order of the strongest pole, and the power $\gamma$ of the strongest logarithmic one |
| `left`, `right` | $f$, $f'$ and $f''$ at a finite end |

The best degree at each $n$ follows from the units. For the new densities [`numbers.tsv`](numbers.tsv) and [`curves.tsv`](curves.tsv) have the numbers of version 1, so they serve for histograms as well.

## Why poles decide

Let $f(x)\sim x^{-\beta}$ at $0$, with $0<\beta<\frac12$, and smooth elsewhere. The least mean loss has order $n^{-r}$, with

| Estimator | $r$ | at $\beta=\frac1{10}$ | $\frac14$ | $\frac25$ | Status | In the literature |
|:--|:--|--:|--:|--:|:--|:--|
| Equal knots, any degree | $\frac{1-2\beta}{2-2\beta}$ | $0.44$ | $0.33$ | $0.17$ | **Paper**, [Theorem 2](../../../splines/knots.md#2-equal-against-free-knots) | |
| One bandwidth in $x$, kernel of any order | the same | $0.44$ | $0.33$ | $0.17$ | **Conjecture**, [checked](../../sim/pole_bandwidths.py) | follows from [Tsybakov (2009)](https://doi.org/10.1007/b13794), Theorems 1.2 and 1.4. Probably in [Cline (1990)](https://doi.org/10.1007/BF00050838), of which we have read only the abstract |
| Gamma kernel, one parameter, pole at the end | $\frac{1-2\beta}{3/2-2\beta}$ | $0.62$ | $0.50$ | $0.29$ | **Conjecture**, [checked](../../sim/gamma_kernel_pole.py) | not found |
| Free knots, splines of degree $s-1$ | $\min\left(\frac{2s}{2s+1},\frac{1-2\beta}{1-\beta}\right)$ | $0.67$, $0.80$, $0.89$ for $s=1,2,4$ | $0.67$ | $0.33$ | **Paper**, same theorem. **Lean** for $s=1$ | the minimax exponent up to logarithms: [Sart (2021)](https://doi.org/10.1214/21-EJS1856), Theorem 1 and Proposition 2, and [Birgé (2014)](https://arxiv.org/abs/0808.1416), 4.4.4 |
| Local bandwidths, kernel of order $s$ | the same, if $h(x)\le cx$ outside the core of the pole | as above | $0.67$ | $0.33$ | **Conjecture** | [Duval and Schmisser (2024)](https://arxiv.org/abs/2407.10673), Example 5 |
| One bandwidth in $y=x^{1-\beta}$ | as without a pole | | | | **Conjecture**. Needs the right $\beta$ | the idea is in Marron and Ruppert (1994), section 5, without this rate |

* **Above $\beta=\frac1{2s+2}$ the degree no longer matters for the rate.** That is $\frac14$ for histograms, $\frac16$ for lines and $\frac1{10}$ for cubics. Exactly there the free-knot rate has an extra $\log n$, which we have not found in the literature. So above $\frac14$ free histogram bins have the same rate as free splines of any degree.
* **Any pole pushes one bandwidth below $n^{-1/2}$**, however weak it is. A logarithmic one gives about $n^{-1/2}(\log n)^{\gamma-1}$ (**Conjecture**, [checked](../../sim/log_pole_bandwidths.py) for $n$ up to $10^7$).
* **Large local bandwidths are a trap in calculations.** Where $f$ is convex, some large bandwidth has no bias at all. So "the best bandwidth at each point" means little without a limit on $h$.
* **Benchmarks.** We have found none that varies the strength of poles in steps. The power poles of [Mildenberger and Weinert (2012)](https://doi.org/10.18637/jss.v046.i10) are all outside $L^2$. An AI agent searched, and ten papers could not be opened. So nothing here is claimed as new.

## The loss of any estimate

[`loss.py`](loss.py) gives $\int(\hat f-f)^2$ over the whole domain, an error, and a status: `ok`, `infinite` or `failed` with a reason. Near a pole, and for spikes, doubling the number of nodes until nothing changes is not safe: a spike of mass $\frac1n$ goes unseen, and an infinite loss can look finite. So an estimator has to say what it is:

| It returns | Loss |
|:--|:--|
| `Pieces(edges, coef)`: a polynomial on each piece | exact, from moments of $f$ |
| `Function(f, breaks, width, support, mass)`: $\hat f(c+d)$ for a point $c$ and an offset $d$, its break points with the exponents beside them, the least length on which it changes, and where it is zero | $\int\hat f^2$ and $\int\hat ff$ on a mesh made from all this |

* An exponent of $-\frac12$ or below means an infinite loss, without any quadrature. Report medians beside means.
* The declared mass is compared with $\int\hat f$. A run that fails this counts as a failure of the estimator.
* Negative estimates are taken as they are. A repaired version is a rule of its own, and so is a binned kernel sum, with its cells stated.

## What favours whom

* **Us.** Poles, jumps and mixed scales reward estimators that adapt to the place, and that is what this project studies. So no mean is taken over problems.
* **Pieces and splines.** The units are made of them, and a fixed $U_n^{(1)}$ makes densities equally hard for them only.
* **Transformations and beta kernels.** They fit pure powers. [`two-terms`](cards/two-terms.md) and [`drawn-poles`](cards/drawn-poles.md) are there for this reason.
* **Against very smooth methods.** The set stops at cubics and kernels of order 4. Series and kernels of infinite order would gain more on analytic densities.

## Left out

Densities outside $L^2$, such as the arcsine law. Other losses. The circle and higher dimensions. Real and rounded data. Sets made by others: whoever wants the Marron and Wand densities can run them beside ours. Poles around $\frac1{10}$ and $\frac16$ have no problem of their own, since version 1 has these levels and nothing happens at the thresholds up to $n=10^6$. For a later version: the order of a pole at $0$ against the tail on $[0,\infty)$, and a valley beside a pole.

## Files

| File | Content |
|:--|:--|
| [`catalogue.json`](catalogue.json), [`members.tsv`](members.tsv) | the new densities and their rows, made by [`series.py`](series.py) |
| [`units.tsv`](units.tsv), [`knots.json`](knots.json) | the units of all 589 densities and the best knots found, by [`units.py`](units.py) and [`run.py`](run.py) |
| [`tags.tsv`](tags.tsv) | the tags, by [`tags2.py`](tags2.py) |
| [`numbers.tsv`](numbers.tsv), [`curves.tsv`](curves.tsv) | the numbers of version 1 for the new densities, by [`build2.py`](build2.py) |
| [`parts2.py`](parts2.py) | the new parts: logarithmic poles, shifted poles, poles with a falling second term |
| [`loss.py`](loss.py) | the loss |
| [`test_units.py`](test_units.py), [`test_parts2.py`](test_parts2.py), [`test_loss.py`](test_loss.py), `python3 tags2.py check` | the checks |

To make it again: `series.py build`, `tags2.py`, `run.py` for all parts (about 25 seconds per density), then `build2.py hist` and `build2.py units`. The hash covers the densities, tables, cards, parts, units and loss, and the hash of version 1.
