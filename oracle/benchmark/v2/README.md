# Plan for version 2 of the benchmark

*Second draft, 2 January 2027, by an AI agent. Two other agents reviewed the first draft. No human has read it. Nothing is built except a [prototype](pieces.py). When version 2 is built, this text is replaced by additions to the [main page](../README.md).*

**In short.** Version 2 makes the [benchmark](../README.md) useful for kernels and splines as well as histograms. It keeps all densities of version 1 and adds about 80 in nine problems. It adds one unit for smooth estimators, which for histograms is the $V_n$ we already have, and a loss for estimates that are not histograms. More than half of the new densities have poles, since poles decide which estimators can be good at all.

## Versions

We expect many versions. These rules let old results stand.

1. **A version only adds.** Version 1 stays as it is, with its [hash](../VERSION). Each later version is a folder with its own densities, rows, tables, cards, code and hash. That hash also covers the hash before it, and the code that computes the units, which version 1 left out.
2. **An id means the same density for ever, and a series never gets new members.** If a density is wrong, its whole series is issued again under a new name, and the old one is listed as withdrawn with the reason. Nothing is withdrawn because of a result.
3. **Wrong numbers for a right density** are corrected in the next version, in a new table. The first case is known: $\int f^2$ has seven digits in version 1, which is too few for splines. The [comparison](../../comparison/README.md) already corrects its losses for this.
4. **Samples never change.** The seed stays as it is in the comparison: a fixed number, a hash of the density's parts, $n$, and the number of the sample. The fixed number $10001$ is from now on the name of a stream and is not raised with the version. The promise is the same uniform numbers, and samples equal up to about $10^{-10}$. Exact equality fails between processors, since the quantile functions differ in the last digits.
5. **A study names version and series**, since a problem can get more series. `select` gives version 1 unless asked for more.
6. **Small versions are fine.** Each gets an audit by an agent that did not build it, and is frozen by the project owner.

Densities and samples that are used again and again invite tuning. So a claim that one rule is best has to be confirmed on new densities, drawn from a stated law. Version 2 gets such a law with poles.

## Why poles decide

Let $f(x)\sim x^{-\beta}$ at $0$, with $0<\beta<\frac12$, and smooth elsewhere. Then the best mean loss has order $n^{-r}$, with

| Estimator | $r$ | at $\beta=\frac1{10}$ | $\frac14$ | $\frac25$ | Status |
|:--|:--|--:|--:|--:|:--|
| Equal knots, splines of any degree | $\frac{1-2\beta}{2-2\beta}$ | $0.44$ | $0.33$ | $0.17$ | **Paper**, [Theorem 2](../../../splines/knots.md#2-equal-against-free-knots) |
| One bandwidth in $x$, kernel of any order | the same | $0.44$ | $0.33$ | $0.17$ | **Conjecture**, [checked](../../sim/pole_bandwidths.py) |
| Gamma kernel, one parameter, pole at the end | $\frac{1-2\beta}{3/2-2\beta}$ | $0.62$ | $0.50$ | $0.29$ | **Conjecture**, [checked](../../sim/gamma_kernel_pole.py) |
| Free knots, splines of degree $s-1$ | $\min\left(\frac{2s}{2s+1},\frac{1-2\beta}{1-\beta}\right)$ | $0.67$, $0.80$, $0.89$ for $s=1,2,4$ | $0.67$ | $0.33$ | **Paper**, same theorem. **Lean** for $s=1$ |
| Local bandwidths, kernel of order $s$ | the same, if $h(x)\le cx$ outside the core of the pole | as above | $0.67$ | $0.33$ | **Conjecture** |
| One bandwidth in $y=x^{1-\beta}$ | as for a density without a pole | | | | **Conjecture**. Needs the right $\beta$ |

* **Above $\beta=\frac1{2s+2}$ the degree no longer matters for the rate.** That is $\frac14$ for histograms, $\frac16$ for lines and $\frac1{10}$ for cubics. Exactly there the free-knot rate has an extra $\log n$. So above $\frac14$ free histogram bins have the same rate as free splines of any degree.
* **Any pole pushes one bandwidth below $n^{-1/2}$**, however weak the pole.
* **Large local bandwidths are a trap in calculations.** Where $f$ is convex, some large bandwidth has no bias at all. So "the best bandwidth at each point" means little without a limit on $h$.
* **The constants come together too.** For $\beta=0.45$ at $n=10^6$ the least mean losses in the prototype are $0.27$ for bins, $0.25$ for lines and $0.24$ for cubics, and $0.66$ for one bandwidth.
* **Literature.** [Duval and Schmisser (2024)](https://arxiv.org/abs/2407.10673), Example 5, treat unbounded densities and local bandwidths. Cline and others wrote earlier on kernels for such densities, which we have not read. Nothing here is claimed as new.

## The unit

$V_n$ is the least mean loss of bins fixed before the data. For smooth estimators:

> $U_n^{(d)}$ is the least mean loss of a spline of degree $d$ on knots fixed before the data. Each knot is either smooth, so that $d-1$ derivatives are continuous, or a full cut.

* **Degree $0$ gives $V_n$**, since a spline of degree $0$ is a histogram. We use $d=0,1,3$.
* **Why not separate pieces**, as in the first draft? They need $d+1$ numbers per piece and a smooth spline needs one. In the limit they lose $0.770$ against $0.442$ for lines, and $0.731$ against $0.299$ for cubics. Good kernels and splines would then often score around $\frac12$.
* **Why cuts?** A smooth spline does badly at a jump. With cuts, $U_n^{(d)}$ is never above the best separate pieces.
* **Limit.** $C_sJ_sn^{-2s/(2s+1)}$ with $s=d+1$, $J_s=\int f^{2s/(2s+1)}|f^{(s)}|^{2/(2s+1)}$ and $C_s=0.826$, $0.442$, $0.299$ for $s=1,2,4$. See the [entry on knots](../../../splines/knots.md).
* **How it is computed.** The knots are searched: the best partitions for separate pieces at 34 prices per number, with and without cuts at the rough points. So the number is the exact loss of some spline, and an upper bound for the least one. For $1-\frac12\cos2\pi x$ lines are $4$ percent below their limit at $n=10^8$, and cubics $8$ percent above. The search can be $20$ percent too high where two rough points lie close together. That has to be better before the freeze.
* **It is a unit and not a bound.** At $n=10^2$ one bandwidth beats lines and cubics by more than 10 percent for 83 of 339 densities, and at $n=10^4$ for 10.

Two more curves give the price of not adapting:

* $E_n^{(d)}$: the same with equal knots. It is to $U_n^{(d)}$ what $E_n$ is to $V_n$.
* $K_n$: one bandwidth, Gaussian kernel, with reflection at the known ends. On $\mathbb R$ also with no reflection. This is the number kernel users will look for. It mixes the price of one bandwidth with that of a kernel and of reflection, so it is not a clean price.

**What the prototype shows** on the 339 densities of version 1 on $[0,1]$ that are not uniform (**Computer-assisted**, geometric means):

| at $n=10^4$ | poles | jumps | no jump or pole, Sobolev order up to 2 | order 2 to 4 | smooth |
|:--|--:|--:|--:|--:|--:|
| bins over lines, $V_n/U_n^{(1)}$ | 1.6 | 1.6 | 3.3 | 3.0 | 3.2 |
| lines over cubics, $U_n^{(1)}/U_n^{(3)}$ | 1.0 | 0.5 | 0.7 | 0.9 | 1.1 |
| one bandwidth over lines, $K_n/U_n^{(1)}$ | 3.2 | 6.9 | 3.0 | 2.2 | 1.6 |

* Version 1 already tells lines from bins.
* It is thin for cubics. They lose at least a third less than lines for 59 densities at $n=10^4$ and for 98 at $10^5$. On $[0,1]$ no density has a finite [Sobolev order](../README.md#classes-for-other-estimators) above $3.5$.

## The loss of any estimate

The loss stays $\int(\hat f-f)^2$ over the whole domain. Near a pole, and for spikes, doubling the number of nodes until nothing changes is not safe. A review showed a spike of mass $\frac1n$ that no such rule saw, and an infinite loss that looked finite. So an estimator has to say what it is:

| It returns | Loss |
|:--|:--|
| **Pieces**: edges and coefficients per piece | exact, from moments of $f$ |
| **A function** $\hat f(c+d)$ for a point $c$ and an offset $d$, its break points, the exponent of $\hat f$ at each side of them, the smallest length on which it changes, and where it is zero | $\int\hat f^2$ and $\int\hat ff$ on a mesh made from all this |

* An exponent of $-\frac12$ or below means an infinite loss, with no quadrature. It is reported as infinite, with medians beside means.
* Each cell is compared with its two halves, until the errors add up to less than $10^{-3}$ of the loss. The mass $\int\hat f$ is checked against the declared one. If this does not work out, the run counts as a failure.
* $\int\hat ff$ is a sum over the parts of $f$, each with its own quantile function. So a pole of $f$ does no harm.
* Direct kernel sums at $n=10^6$ take minutes per sample. A binned version is a rule of its own, with its cells stated.
* Offsets matter only for an $\hat f$ with its own pole inside the domain. The sample itself has no trouble there.
* Negative estimates are taken as they are. A repaired version is a rule of its own.

## New problems

| Problem | What moves | Held fixed | Rows | Poles |
|:--|:--|:--|--:|:-:|
| `order` | $U_n^{(1)}/U_n^{(3)}$ at $n=10^4$, from $0.7$ to $4$ | $U_n^{(1)}$ at $n=10^4$ | 8 | |
| `smoothness` | $e=1,1.5,\dots,3.5$ in $(x-x_0)_+^e$, one rough point, and a smooth control | $U_n^{(1)}$ at $n=10^4$ | 7 | |
| `ends` | two series: the slope at the ends, and the order of a zero at one end, $\frac12$ to $3$ | slope: all $J_s$, by moving a wave around the circle. Zero: $U_n^{(1)}$ | 10 | |
| `one-bandwidth` | $F_2=\bigl(\int f''^2\bigr)^{1/5}/J_2$, which is at least $1$ | $J_2$ | 8 | |
| `log-poles` | $(1+\log\frac1x)^\gamma$, $\gamma=\frac12,1,2$, at an end and inside, and controls | the range of $V_n$ at $n=10^4$ | 8 | yes |
| `look-alike` | for two poles, five bounded partners $(x+\delta)^{-\beta}$. $\delta$ is set so that a test could tell them apart from $n=10^2,\dots,10^6$ on | all but the neighbourhood of the pole | 12 | yes |
| `two-terms` | the second term of a pole, $x^{-\beta}(1+cx^\kappa)$ | $\beta$ and the mass near the pole | 6 | yes |
| `pole-domain` | four poles at an end, each with the domain known and unknown | the density | 8 | yes |
| `drawn-poles` | nothing: twelve draws from a stated law of mixtures with poles | | 12 | yes |

What we expect, to be fixed on the cards before any rule is run:

* **`smoothness`**: with free knots one rough point changes no rate. Equal knots get $n^{-(2e+1)/(2e+2)}$ until the degree is reached.
* **`log-poles`**: free knots keep the full rate for every degree. One bandwidth has about $n^{-1/2}(\log n)^{\gamma-1}$ (**Conjecture**, [checked](pieces.py) for $n$ up to $10^7$).
* **`look-alike`**: before the critical $n$ no method can know which one it has, so a method that reacts to the pole pays on the partner. This is the fairest test for rules that look for poles, histograms included.
* **`two-terms`**: a transformation made for a pure power loses its advantage.

**Dropped after the review.** Poles around $\frac1{10}$ and $\frac16$: version 1 has these levels, and nothing happens at the thresholds up to $n=10^6$. A pole beside a bump: too close to `two poles`. **For 2.1:** the order at $0$ against the tail on $[0,\infty)$, and a valley beside a pole.

**Used again, without new rows:** [`poles`](../cards/poles.md), [`modes`](../cards/modes.md), [`waves`](../cards/waves.md), [`tails`](../cards/tails.md), [`domain`](../cards/domain.md), [`natural`](../cards/natural.md). Densities with log tails are cut off when sampled, so they stay out of the results for kernels.

**New tags:** $J_s$ and $F_s$ for $s=2,4$, or that they are infinite. Logarithmic poles. $f,f',f''$ at the ends. The best degree at each $n$.

## What favours whom

* **Us.** Poles, jumps and mixed scales reward estimators that adapt to the place, and that is what this project studies. So no mean is taken over problems.
* **Pieces and splines.** The unit is made of them, and fixing $U_n^{(1)}$ makes densities equally hard for them only.
* **Transformations and beta kernels.** They fit pure powers. `two-terms` and `drawn-poles` are there for this reason.
* **Against very smooth methods.** The plan stops at cubics and kernels of order 4. Series and kernels of infinite order would gain more on analytic densities.

## Left out

Densities outside $L^2$, such as the arcsine law. Other losses. The circle and higher dimensions. Real and rounded data. Sets made by others: whoever wants the Marron and Wand densities can run them beside ours. The choice of rules and a simulation, which is a study of its own.

## Steps

1. **Units and loss** on $[0,1]$: finer edges where they matter, a better search for knots, $E_n^{(d)}$. Check all against the audit's code, closed forms and simulation.
2. **The same for $[0,\infty)$ and $\mathbb R$**, where the prototype does not work yet.
3. **New parts**: logarithmic poles, shifted poles, and poles with a smooth outer end. They go in a file of version 2, since the old one is part of the frozen hash.
4. **Densities and cards**, by problem.
5. **Literature check** of the kernel rows in the table of rates.
6. **Audit** by an agent with its own code.
7. **Freeze** as 2.0 by the project owner.

Steps 1, 3 and 5 can be done side by side.
