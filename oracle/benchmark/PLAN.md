# Plan: a benchmark set of densities

**Status: first draft, 1 January 2027, written by an AI agent. Not yet reviewed. No human has read this. Nothing is implemented.**

## What it is for

A large set of densities that covers the ground where this project has theorems, with exact tags for each density. The paired study of all rules (F1 in [THREADS.md](../../THREADS.md)) will run on it, and so can any later simulation here. This plan is about the densities only. It does not choose rules to compare.

Decided by Jonas:

* The loss is $\int(H-f)^2$ only.
* The domains are $[0,1]$, $[0,\infty)$ and $\mathbb R$. Rules that do not know the domain may be run too.
* The set is big. It keeps to classes that we cover with some result.
* It is designed for its purpose. It does not extend or contain the sets of Marron and Wand, Jones and Henderson, or anyone else. No density gets in because it is in another set.

**Why not a list from the literature?** The 15 mixtures of Marron and Wand are all analytic with normal tails. They have no jump, pole, flat piece or heavy tail. So most of our theorems cannot show on them, and we cannot say what an average over them means.

## Three principles

1. **Every density earns its place by what it tests**: it fills a cell of the design in the tag space, or it is one step on a dial. Its entry names that reason. Being well known is not a reason.
2. **Tags are proved or computed, never judged by eye.** A class tag follows from how the density is built. A number is computed to a stated accuracy in two ways.
3. **Coverage is checked by a program.** Each theorem of the survey becomes a condition on the tags. Each density must meet the condition of at least one theorem, and each theorem must be met by at least eight densities in at least two families.

## Tags

### A. Class tags, exact

| Tag | Values | Matters for |
|:--|:--|:--|
| Domain | $[0,1]$, $[0,\infty)$, $\mathbb R$ | which limit theorem |
| Rough points | list of (place, side, exponent, does $f$ vanish there) | all below |
| Roughness $p^*=\sup\{p:V_p(f^2)<\infty\}$ | $(\frac12,\infty]$ | rates, [Theorem 8.1](../survey.md#six-limits) |
| $f\in H^1$, bounded variation, $C^1$, $C^2$, tame | yes or no | hypotheses |
| Lower bound $f\ge\varepsilon$ | yes or no | AIC |
| Largest pole order $\beta$ | $[0,\frac12)$ | the rate if $\beta\ge\frac14$ |
| Jumps, kinks, cusps | numbers | equal bins, trees |
| Stationary points, mass on flat pieces | number, share | prices, ties |
| Turns | number of monotone pieces | taut string |
| Tail | none, exponential, power $a$ for $x^{-1-a}$ | number of bins |
| Place of rough points | dyadic, rational, other | trees, [Theorem 11](../entries/roughness.md#a-floor-by-the-crowd) |

If $f^2$ behaves like $c_1+c_2|x|^s$ at a point with $0\ne s<1$, or jumps there ($s=0$), this point gives $p^*=\frac1{1-s}$. The least value over all points counts. Here $s$ is the exponent $e$ of $f$ where $f>0$, $s=2e$ where $f$ vanishes, and $s=-2\beta$ at a pole. So

| | $s$ | $p^*$ |
|:--|:--|:--|
| Cusp $1+\lvert x\rvert^{0.3}$ | $0.3$ | $\frac{10}7$ |
| Zero $\sqrt x$ | $1$ | $\infty$, though $f\notin H^1$ |
| Jump | $0$ | $1$ |
| Pole $x^{-\beta}$ | $-2\beta$ | $\frac1{1+2\beta}$, and $\frac23$ at $\beta=\frac14$ |

### B. Numbers from the natural length

The natural length is $\ell(x)=\bigl(\frac f{nf'^2}\bigr)^{1/3}=\frac{1}{\theta(x)n^{1/3}}$ with $\theta=(f'^2/f)^{1/3}$ ([survey, section 1](../survey.md#1-the-natural-length)). It can be computed for every density in the set, almost everywhere. Everything to first order is a functional of it.

| Number | Formula | Meaning |
|:--|:--|:--|
| $J$ | $\int\theta f$ | the loss of the best histogram is $CJn^{-2/3}$ |
| $\Theta$ | $\int\theta$ | there are $\Theta n^{1/3}$ natural lengths |
| $F$ | $\frac{(\int f'^2)^{1/3}}J=\frac{\lVert\theta(X)\rVert_3}{\lVert\theta(X)\rVert_1}$, $X\sim f$ | the price of equal bins. It is $1$ exactly if $\theta$ is constant, that is, if $\sqrt f$ is linear |
| Profile | the quantiles of $\log\theta$, weighted by $\theta f$ | how much the natural length varies where the loss is |
| $N(x)$ | $nf\ell=(n^2f^4/f'^2)^{1/3}$ | expected observations in one natural length |

$F$ and the profile do not change if $x$ is rescaled. $J$ and $\Theta$ must be read per unit of length.

### C. Numbers for a real sample size

The limit says nothing about a given $n$ (open problem 8 of the survey). Two numbers say when it starts.

* **Resolved share.** The local model needs that one natural length holds many observations, and that $f$ is nearly a line over it. Let $\kappa(x)=\ell(x)\,|f''|/|f'|$. The share of $J$ that comes from the $x$ with $N(x)\ge10$ and $\kappa(x)\le1$ is computed for each $n$.
* **Onset.** Let $V_n$ be the least mean loss over partitions fixed before the data. It can be computed without simulation, by dynamic programming with edges on a fine grid. The onset $n_0$ is the least $n$ from which on $V_n$ stays within 20 percent of $0.8255\,Jn^{-2/3}$.

Also $V_n$ and the least mean loss $E_n$ of equal bins are stored for $n=10^2,10^{2.5},\dots,10^6$. So the real price of equal bins at $n$, $E_n/V_n$, stands beside its limit $F$.

## The densities

All are mixtures of a few parts with closed forms for $f$, $f'$ and the distribution function. So the loss of any histogram is exact, and sampling is exact up to rounding.

### Dials on $[0,1]$

| Family | Dial | Tests |
|:--|:--|:--|
| Uniform and steps | number, place and size of the steps | $J=0$, ties, flat pieces |
| Slope $1+b(x-\frac12)$ | $b$ from $0.1$ to $2$ | weak trends |
| Powers $ax^{a-1}$ | $a$ from $1.1$ to $10$ | zeros, $F=1$ at $a=3$ |
| Beta | $(a,b)$ | both ends at once |
| Cut normal and exponential | width | concentration |
| Slope plus jump | size, place, number | bounded variation |
| Cusps up and down, kinks | exponent, place | $1<p^*<\infty$ |
| Poles | $\beta=0.05,\dots,0.45$; at $0$, $\frac13$, $\frac1{\sqrt2}$; one or two sides; share of the mass | $p^*<1$, rates |
| Spike on a slope | mass and width, each over three decades | $F$ and the onset |
| Waves $1+a\sin2\pi kx$ | $k$ to $32$, $a$ | turns |
| Bumps with widths $2^{-k}$ | number | unequal scales |
| Endless zigzags at a point | $p^*$ between $\frac23$ and $2$ | not tame |
| Plateaus with ramps | share of flat mass | flat pieces |

### Dials on $[0,\infty)$ and $\mathbb R$

Gamma, Weibull, log-normal, Lomax, log-logistic, Fréchet and half-Cauchy. Normal, Student $t$, Laplace, logistic, Gumbel, generalized normal. Mixtures of two scales (ratio to $1000$), of two places (distance to $1000$), with a spike, a jump or a wave. Here only densities of bounded variation or in $H^1$ have a limit theorem. Gamma densities with a pole are covered by the [law of the number of bins](../survey.md#how-much-the-number-varies) only.

### Composites

A design that fills the space: pairs and triples of features (pole, jump, cusp, spike, wave, plateau, tail) on one domain, with dials drawn so that the cells of the tag space are filled. Cells: $p^*$ in $\{\infty,(1,\infty),1,(\frac23,1),\le\frac23\}$, $F$ in $\{<1.1,<1.5,<3,\ge3,\infty\}$, turns in $\{0,1,2\text{–}4,\ge5\}$, flat mass in $\{0,\text{some},\text{all}\}$. Impossible cells are listed with a reason.

### Traps

Densities that change with $n$, from our lower bounds: $1\pm b_n(x-\frac12)$ ([Theorem 4.4](../survey.md#what-is-impossible)), the densities of Theorem 4.3, and the one where every rule fails at $p=\frac23$. They are kept apart and never enter an average.

### A random population

A distribution over densities: draw the domain, the number of parts, the parts and their dials. An average over the fixed set depends on who chose it. An average over this population has a meaning, with a visible choice. It uses the same parts and gets the same tags.

## Size and problem tags

There is no target for the size. A density stays if it tests something the others do not. Anything below 1000 is fine.

There is no small or medium version. Instead each density has **problem tags**, and a study takes the subset with the tag of its problem. A density can have several. Each problem tag has one sentence that says what the subset tests, a rule on the tags A to C that decides membership, and the densities in it are chosen so that the thing in question moves and the rest stays as still as possible.

| Problem tag | What it tests | Rule, roughly |
|:--|:--|:--|
| `equal-vs-free` | what free widths are worth | $F$ from $1$ to $\infty$, smooth otherwise |
| `h1-limit` | does a rule reach its constant | $H^1$, early onset |
| `onset` | small samples | fixed $F$, onset from $10^2$ to beyond $10^6$ |
| `poles` | rates at poles | $\beta$ from $0.05$ to $0.45$ |
| `roughness` | $p^*$ | all levels of $p^*$ |
| `jumps` | edges at the right place | bounded variation, not $H^1$ |
| `flat` | false cuts | flat mass, $J=0$ |
| `stationary` | prices where $f'=0$ | isolated zeros of $f'$ |
| `turns` | the taut string | many monotone pieces against natural lengths |
| `grid-place` | dyadic trees | the same feature at different places |
| `tails` | unbounded domains, unknown domain | tail power |
| `bin-count` | the number of bins | the densities of the count theorems and their neighbours |
| `weak-trend` | nearly uniform | few natural lengths |
| `trap` | our lower bounds | may change with $n$, never averaged |

## Checks

1. The mass is 1, $f'$ agrees with differences of $f$, and samples agree with the distribution function (Kolmogorov distance, $10^6$ points).
2. $J$, $R$ and $\Theta$ by two methods, equal to $10^{-3}$, and equal to closed forms where we have them.
3. Each class tag is derived by rule from the rough points, and tested with numbers: for instance the sum in $V_p$ on finer partitions stays bounded below $p^*$ and grows above it.
4. $V_n$ on grids of two sizes, and never below the bounds we have.
5. The coverage table of theorems against densities has no empty row or column.
6. A second AI agent checks by hand the tags of at least one density from each family.

## Files

`oracle/benchmark/`: `parts.py` (building blocks), `catalogue.py` (the set), `tags.py`, `coverage.py`, `test.py`, `catalogue.tsv` (all tags), a gallery of plots, and `README.md`, which replaces this plan. Python with NumPy and SciPy. An export as tables for other languages.

## Order of work

1. Parts and their tests. 2. The $[0,1]$ dials and class tags. 3. Numbers B and C. 4. The other domains. 5. Coverage table, then composites to fill the holes. 6. Problem tags, gallery. 7. Population and traps. 8. Check by a second agent.

## Left out for now

* Rounded data and ties: a property of the data, not of the density. A wrapper can round any sample later.
* Poles on $[0,\infty)$ and $\mathbb R$ as a topic of its own, densities outside $L^2$, and densities that are not in any class of ours.
* Smoothness beyond $C^2$: it does not help a histogram.
* Real data.
