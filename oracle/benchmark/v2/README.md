# Plan for version 2 of the benchmark

*Draft of 2 January 2027, by an AI agent. Not reviewed, and no human has read it. Nothing is built except a [prototype](pieces.py). When version 2 is built, this text is replaced by additions to the [main page](../README.md).*

**In short.** Version 2 makes the [benchmark](../README.md) useful for kernels and splines as well as histograms. It keeps all densities of version 1, and adds about 130 densities in 10 problems, two units for smooth estimators, and a loss for estimates that are not histograms. Poles get more room than is usual, since they decide which estimators can be good at all.

## Versions

We expect many versions. These rules let old results stand.

1. **A version only adds.** Version 1 stays as it is, with its [hash](../VERSION). Each later version is a folder with its additions: densities, rows, tables, cards, and its own hash, which also covers the hash before it.
2. **An id means the same density for ever.** If a density turns out to be wrong, it is listed as withdrawn with the reason, and the corrected one gets a new id. Nothing is withdrawn because of a result.
3. **A series never gets new members.** New densities form new series, so a mean over an old series keeps its meaning.
4. **The same density gets the same samples in all versions.** The seed is made from the density, $n$ and the number of the sample. So a study can be extended: only new rows, or new rules, have to be run.
5. **A study names its version.** `select(..., version=1)` gives the rows of version 1. The [comparison](../../comparison/README.md) uses 1.0.1, and nothing here changes it. No shared file is touched before its runs are done.
6. **Small versions are fine.** A 2.1 with one new problem is better than a long wait for a 3.0. Each gets an audit by an agent that did not build it, and is frozen by the project owner.

Samples that are used again and again invite tuning, even without intent. So a claim that one rule is best should be confirmed on fresh samples, with another first number in the seed.

## What version 1 already gives

It has 340 densities on $[0,1]$, and 170 on $[0,\infty)$ and $\mathbb R$. Among the 510, 75 have poles, at ends and inside, and 75 have jumps.

The gap is at high smoothness. On $[0,1]$ no density has a finite [Sobolev order](../README.md#classes-for-other-estimators) above 3.5. The prototype compares the best piecewise cubics with the best piecewise lines, on the 339 densities of version 1 on $[0,1]$ other than the uniform (**Computer-assisted**):

| $n$ | $10^2$ | $10^3$ | $10^4$ | $10^5$ | $10^6$ |
|:--|--:|--:|--:|--:|--:|
| cubics lose at least a third less than lines | 4 | 6 | 23 | 88 | 125 |

So with version 1 alone, a method of high order would look useless at the sample sizes that matter, and we could not say if this is the method or the choice of densities.

## Why poles decide

Let $f(x)\sim x^{-\beta}$ near $0$, with $0<\beta<\frac12$. Then the best possible loss is of order $n^{-r}$, with

| Estimator | $r$ | at $\beta=\frac1{10}$ | $\frac14$ | $\frac2{5}$ |
|:--|:--|--:|--:|--:|
| One bandwidth, kernel of any order | $\frac{1-2\beta}{2-2\beta}$ | $0.44$ | $0.33$ | $0.17$ |
| Pieces of degree $s-1$, or a kernel of order $s$ with the best local bandwidths | $\min\left(\frac{2s}{2s+1},\frac{1-2\beta}{1-\beta}\right)$ | $0.67$, $0.80$, $0.89$ for $s=1,2,4$ | $0.67$ | $0.33$ |

* **Order stops to matter at $\beta=\frac1{2s+2}$**: at $\frac14$ for histograms, $\frac16$ for lines and usual kernels, $\frac1{10}$ for cubics and kernels of order 4. From $\beta=\frac14$ on, free histogram bins have the same rate as all the others.
* **Any pole takes the rate from one bandwidth.** It gets less than $n^{-1/2}$, however weak the pole. From $\beta=\frac1{2s+2}$ on that is exactly half of the exponent that local smoothing could have.
* **At $n=10^6$ the constants agree too.** For $\beta=0.45$ the units $V^{(0)}$, $V^{(1)}$, $V^{(3)}$ are $0.27$, $0.26$, $0.26$.
* **Status.** For histograms this is [Theorem 8.3](../../survey.md#poles). For the rest it is a **Conjecture** from a scaling argument. Checked numerically for [kernels](../../sim/pole_bandwidths.py) up to $n=10^{12}$, and for pieces with the prototype. For weak poles the exponents are still far from the limit at $n=10^6$: at $\beta=\frac1{10}$ cubics show $0.76$ and not $0.89$. Literature not checked.

## Units

The unit of version 1 is $V_n$, the least mean loss of bins fixed before the data. The same idea works for pieces of any degree.

* **$V_n^{(d)}$**, $d=1,3$: the least mean loss of pieces of degree $d$ on a partition fixed before the data. $V_n^{(0)}=V_n$. It is exact, by the same dynamic programming. With 500 edges the prototype takes less than a second per density and has $V_n$ within half a percent for 95 percent of the densities at $n\le10^3$. At $n=10^6$ it needs more edges, as version 1 does.
* **$K_n$**: the least mean loss of a Gaussian kernel with one bandwidth, which knows the domain and reflects at its ends. Exact on $[0,1]$, by a cosine series. $K_n/V_n^{(1)}$ is the price of one bandwidth, like $E_n/V_n$ for equal bins. At $n=10^4$ it is $1.0$ for the smooth densities, $2.5$ for those with poles and $6.8$ for those with jumps (geometric means).
* **The limit** is $C_sJ_sn^{-2s/(2s+1)}$ with $s=d+1$ and $J_s=\int f^{2s/(2s+1)}|f^{(s)}|^{2/(2s+1)}$, where $C_s=0.826,0.770,0.731$ for $s=1,2,4$. **Conjecture** for $s>1$, by the usual calculation. It is approached slowly: for $1-\frac12\cos2\pi x$ see `python3 pieces.py limits`.

**These are units and not bounds.** The pieces need not fit together, and a spline that is continuous pays for fewer numbers. At $n=10^2$ one bandwidth beats all pieces of degree 0 to 3 by at least 10 percent for 48 of the 339 densities. So a ratio below $1$ is possible and means nothing bad.

## The loss of any estimate

The loss stays $\int(\hat f-f)^2$ over the whole domain. Today `loss` takes edges and heights only. Version 2 adds

* **pieces of any degree**, exactly up to rounding, from the moments of $f$ on each piece,
* **any function**, with $\int\hat f^2$ by quadrature between break points that the estimator gives, and $\int\hat ff$ over $u=F(x)$, where a pole of $f$ does no harm.

It has to be right near a pole at distances like $10^{-20}$, because much of the loss can be there. The number of nodes is doubled until the loss moves by less than $10^{-3}$ of itself, and otherwise the value is marked. Some kernels put so much mass at an end that their own integral of $\hat f^2$ is infinite. That is a result and is reported as infinite, with medians beside means. Negative estimates are taken as they are, and a repaired version counts as a rule of its own.

A pole inside the domain has a floor. Numbers near $\frac57$ are about $10^{-16}$ apart, so no estimator can see closer. We keep $\beta\le0.45$ and state the share of $\int f^2$ within that distance.

## New problems

Each has one factor that moves and a stated expectation, as before. Poles have about a third of the rows.

| Problem | What moves | Held fixed | New rows | Must have |
|:--|:--|:--|--:|:-:|
| `order` | the $n$ from which cubics lose a third less than lines, from $10^{2.5}$ to $10^6$ | $V^{(1)}$ at $n=10^4$ | 12 | yes |
| `smoothness` | the order of one rough point: $\lvert x-x_0\rvert^e$ with $e$ from $1.5$ to $6$, whole and not | $V^{(1)}$ at $n=10^4$ | 16 | yes |
| `ends` | the slope at an end with $f>0$, and the order of a zero there, from $\frac12$ to $3$ | the shape inside | 20 | yes |
| `pole-order` | $\beta$ around $\frac1{10}$ and $\frac16$, in a smooth density. None too near a threshold, one exactly at each | mass of the pole | 10 | yes |
| `log-poles` | $(\log\frac1x)^\gamma$, $\gamma=\frac12,1,2$, at an end and inside | $V^{(0)}$ at $n=10^4$ | 8 | yes |
| `look-alike` | pairs of a pole and a bounded density. The factor is the $n$ at which a test could tell them apart, $30$ to $10^5$ | everything away from the pole | 12 | yes |
| `pole-and-bump` | the distance from a pole to a smooth bump, $0.01$ to $0.6$ | pole and bump | 8 | yes |
| `one-bandwidth` | the ratio of two smooth scales in one density, $1$ to $100$ | $V^{(1)}$ at $n=10^4$ | 12 | yes |
| `valley-at-pole` | the height of a valley between a pole and a mode, down to $0$ | pole and mode | 6 | no |
| `origin-and-tail` | on $[0,\infty)$, the order at $0$ against the tail: $5\times5$ | the quartiles | 25 | no |

* **Logarithmic poles** are the extreme case for one bandwidth. $J_s$ is finite for every $s$, so local smoothing keeps its full rate, while one bandwidth has about $n^{-1/2}$ (**Conjecture**, same argument). Version 1 has none.
* **Look-alikes** ask if a method reacts to a pole that the data cannot show yet. They are a fair test for rules that look for poles. They are also useful for histograms.
* **Used again, without new rows:** [`poles`](../cards/poles.md), `zigzag` of [`turns`](../cards/turns.md), `modes`, `waves`, `tails`, `domain`, and [`natural`](../cards/natural.md). Straight lines and parabolas are to pieces of degree 1 and 3 what flat pieces are to histograms, and version 1 has many of both.
* All new densities also get the numbers of version 1, so they can be used for histograms.

## New tags

$J_s$ for $s=2,4$, or that it is infinite. The thresholds $\frac1{2s+2}$ that the worst pole crosses. $f$, $f'$ and $f''$ at the ends. The $n$ from which $V_n^{(d)}$ is within 20 percent of its limit. The best degree among 0 to 3 at each $n$.

## What favours whom

* The units are made of pieces, and so are histograms and splines. $K_n$ is there as a counterweight.
* Pure powers and beta densities flatter kernels and transformations made for them. So each pole comes with two different surroundings.
* Densities made of polynomials flatter polynomial estimators. No series may consist of them alone.

## Left out for now

Densities outside $L^2$, such as the arcsine law, since the loss is infinite. Other losses. The circle and higher dimensions. Real and rounded data. Choice of rules, settings and a simulation: that is a study of its own, with its own plan.

## Steps

1. **Review** of this plan by two agents: one on kernels and splines, one on the numerics at poles. Then a second draft.
2. **Units and loss.** Check $V_n^{(0)}$ against the frozen curves, the loss against simulation and closed forms, and the limits for $s=2,4$.
3. **Literature check** of the two tables of rates, and of which classes our own theorems on [splines](../../../splines/README.md) cover.
4. **Densities and cards**, by problem. First the eight marked *yes*.
5. **Audit** by an agent with its own code.
6. **Freeze** as 2.0 by the project owner.

Steps 2 to 4 can be done side by side after the review.

## To decide

* **Highest order.** The plan stops at cubics and kernels of order 4. Higher orders need larger $n$ than $10^6$ to show.
* **Size.** All ten problems, or the eight first and the other two as 2.1. I suggest the eight.
