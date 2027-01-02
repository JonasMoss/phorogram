# A benchmark set of densities

**[Version 2](v2/README.md)** adds 79 densities, units for kernels and splines, and a loss for any estimate. This page is about version 1, which stays as it is.

*Version 1.0.1, 2 January 2027. **Frozen.** Made by AI agents. The [log](#versions) says what has been checked. No human has read this.*

**What it is.** 566 densities on $[0,1]$, $[0,\infty)$ and $\mathbb R$ with exact numbers about each, in 21 problems. It is made for simulations of histograms, and covers the ground where this project has theorems. Twenty rules have been [run on it](../comparison/README.md), after it was frozen.

**What favours us**, to have it said first:

* The loss is $\int(H-f)^2$, which is the loss of our theorems.
* The densities belong to classes that we cover with some result. Other classes are missing.
* Most densities come with a known domain.
* We made the set, and we have rules of our own. The [rules of use](#rules-of-use) are there for this reason.

It was designed from our questions, and one problem, [`natural`](cards/natural.md), has shapes like those of real data instead. It does not extend, contain or replace the sets of Marron and Wand, of Jones and Henderson, or anyone else's.

## The problems

Each problem is an experiment: one factor moves, and the rest is held as still as possible. Its **card** says what the factor is, what moves along, which result is expected and with what status, and which rules should lose. A density can serve in several problems.

| Problem | What moves | Rows |
|:--|:--|--:|
| [`onset`](cards/onset.md) | natural lengths per monotone piece: how nearly uniform $f$ is | 16 |
| [`equal-vs-free`](cards/equal-vs-free.md) | $F$, the price of equal widths | 13 |
| [`equal-choice`](cards/equal-choice.md) | $u$ and $\rho$, which decide how well cross-validation and AIC choose the number of equal bins | 23 |
| [`turns`](cards/turns.md) | number of turns | 15 |
| [`waves`](cards/waves.md) | number of equal modes, in step with a grid or not | 39 |
| [`modes`](cards/modes.md) | number of clear modes of different sizes | 28 |
| [`hidden`](cards/hidden.md) | width of a ripple that a pilot may miss | 11 |
| [`flat`](cards/flat.md) | probability $q$ of the flat pieces | 25 |
| [`stationary`](cards/stationary.md) | order of a single point with $f'=0$ | 8 |
| [`first-cut`](cards/first-cut.md) | what the first cut gains | 12 |
| [`few-cuts`](cards/few-cuts.md) | how nearly two partitions into few bins tie | 16 |
| [`poles`](cards/poles.md) | order, number and distance of poles | 44 |
| [`roughness`](cards/roughness.md) | $p^*$, at equal difficulty | 20 |
| [`jumps`](cards/jumps.md) | number and height of jumps | 17 |
| [`place`](cards/place.md) | place of one rough point | 17 |
| [`tails`](cards/tails.md) | the tail | 19 |
| [`domain`](cards/domain.md) | what it costs not to know the domain | 24 |
| [`unbounded`](cards/unbounded.md) | six of the problems above, on $[0,\infty)$ and $\mathbb R$ | 48 |
| [`natural`](cards/natural.md) | nothing in order: shapes like those of real data | 70 |
| [`trap`](cards/trap.md) | $f$ changes with $n$, so that no rule can do well | 56 |
| [`composite`](cards/composite.md) | several features at once | 67 |

Every row has a role. A *series* row has a value of the factor and obeys the condition of its problem. A *control* lacks the feature. A *near miss* breaks exactly one condition of a theorem. A *composite* has several features.

The 56 densities of `trap` are marked special. They change with $n$, have to be asked for, and enter no average.

## How to use it

```python
from bench import select, density, numbers, curve

for r in select('poles', series='end'):        # the rows, with id and value of the factor
    m = density(r['id'])
    x = m.sample(1000, [1, 7])                 # the same sample on every machine. The seed is a list of integers
    f2 = numbers(r['id'])['f2']                # the integral of f^2
    m.loss(edges, heights, f2)                 # the exact loss of a histogram, over all of R
    curve(r['id'], 'V')                        # the least mean loss of bins fixed before the data, at the nine n
```

| File | Content |
|:--|:--|
| [`catalogue.json`](catalogue.json) | each density as a mixture of parts: weight, kind, parameters, place, scale, mirrored or not |
| [`members.tsv`](members.tsv) | one row for each density and problem |
| [`numbers.tsv`](numbers.tsv), [`curves.tsv`](curves.tsv) | the numbers and curves of the next section |
| [`coverage.tsv`](coverage.tsv) | the theorems against the densities |
| [`classes.tsv`](classes.tsv) | [Sobolev order and shape](#classes-for-other-estimators) of each density, by [`classes.py`](classes.py). Added after the freeze and not in the hash |
| [`vectors.tsv`](vectors.tsv) | $f$, $f'$ and the distribution function at some places, to check an implementation in another language |
| [`gallery.html`](gallery.html) | a picture of each density |
| [`bench.py`](bench.py) | the functions above. `python3 bench.py` checks that the files are those of the frozen versions |
| [`VERSION`](VERSION) | the version and its hash |
| [`parts.py`](parts.py), [`tags.py`](tags.py), [`curves.py`](curves.py) | the parts, the numbers, the curves |
| [`series/`](series), [`cards/`](cards) | the recipe and the card of each problem |

To make it again: `python3 test.py` (seconds), `python3 build.py` (three minutes), `python3 cover.py`, `python3 vectors.py`, `python3 gallery.py`. With names of problems `build.py` prints a report and writes nothing. [`cards.py`](cards.py) gives two numbers on the cards that are not in the tables.

## The numbers

**They belong to a density together with its declared domain.** On $[0,\infty)$ the exponential density is smooth. On $\mathbb R$ it has a jump.

### Rough points

The basic data are the special points $x_0$ of $f$. Let $d=|x-x_0|$. On each side either $f\sim c\,d^e$ or $f-c_0\sim c\,d^e$ with $c_0>0$, and the derivatives behave as the formula says. A pole of order $\beta$ has $e=-\beta$, a kink $e=1$, a smooth peak $e=2$. Jumps are stored as such. What follows is decided by these points, never by numerical integration. On a bounded domain, with finitely many of them and $f\in C^2$ elsewhere:

| Property | Holds if |
|:--|:--|
| $f\in L^2$ | all $e>-\frac12$ |
| $J<\infty$ | all $e>-\frac14$ |
| Bounded variation | no pole |
| $f\in H^1$ | no jump, and all $e>\frac12$ |
| Condition (S) of [Theorem 6.1](../survey.md#equal-bins-aic-and-hindsight) | no jump, and all $e\ge1$ |

Let $p^*=\sup\{p:V_p(f^2)<\infty\}$, see [the entry](../entries/roughness.md#setting). On unbounded domains it is taken over bounded intervals. Each point gives a value, and the least one counts:

| Point | $p^*$ | Is $V_{p^*}$ finite? |
|:--|:--|:--|
| Cusp $c_0+c\,d^e$, $0<e<1$, $c_0>0$ | $\frac1{1-e}$ | no |
| Zero $d^e$, $0<e<\frac12$ | $\frac1{1-2e}$ | no |
| Jump | $1$ | yes |
| Pole of order $\beta<\frac14$ | $\frac1{1+2\beta}$ | no |
| Pole of order $\beta\ge\frac14$ | none | |
| Endless zigzag with corners at $k^{-q}$ and swings of order $k^{-r}$ on a positive background, $r<q+1$ | $\frac q{q+1-r}$ | no |
| Anything smoother | $\infty$ | |

Endless zigzags are in $H^1$ if $p^*>2$, and meet (S) if $r>q+\frac32$. The code cuts them at 2000 corners. The integrals in the table below and the turns are those of the endless density, and $f$ itself, $\int f^2$ and the curves are those of the cut one.

### Numbers from the natural length

Let $\theta=(f'^2/f)^{1/3}$, so the natural length is $\ell=\theta^{-1}n^{-1/3}$ ([survey](../survey.md#1-the-natural-length)).

| Number | Formula | Why |
|:--|:--|:--|
| $J$ | $\int\theta f$ | the least loss is about $CJn^{-2/3}$, with $C\approx0.22$ for the best bins for the sample |
| $\Theta$ | $\int\theta$ | $S_n=\Theta n^{1/3}$ is the number of natural lengths |
| $F$ | $(\int f'^2)^{1/3}/J$ | the limiting price of equal bins. $F\ge1$, with equality if $\lvert(\sqrt f)'\rvert$ is constant |
| $q$ | $P(f'(X)=0)$ | flat mass. $F\ge(1-q)^{-2/3}$ |
| $u$ | $\int ff'^2/(\int f'^2\int f^2)$ | the constant of cross-validation, [Theorem 6.2](../survey.md#equal-bins-aic-and-hindsight) |
| $\rho$ | $\bigl(\int\frac{f'^2}f/\int f'^2\bigr)^{1/3}$ | AIC aims at $\rho$ times the best number of equal bins ([entry](../entries/regular.md#aic-and-cross-validation)) |
| $s_n$ | $S_n$ over the number of monotone pieces | natural lengths per monotone piece. A jump is a piece of its own, and a one-sided pole adds turns |
| $B$ | $\int(f\lvert f'\rvert)^{1/3}$ | the number of bins, [Theorem 7.1](../survey.md#7-what-the-best-histogram-looks-like) |
| $M_n$ | $\int\min\{f^2,n^{-2/3}(f\lvert f'\rvert)^{2/3}\}$ | the order of the loss if $J=\infty$ |

If $x$ is rescaled by $\sigma$, then $J$ becomes $J/\sigma$, and $F$, $\Theta$, $q$, $u$, $\rho$ and $B$ stay. If $f\notin H^1$, then $u$ and $\rho$ are empty and $F=\infty$, and if $J$ is $0$ or $\infty$, $F$ is empty.

The tables also have $\min f$, the number of turns, the jumps with their places and heights, the share of the bias of one bin that the best cut and the best two cuts remove, the places of the rough points (`rational` if the denominator is at most $64$), the values at the two ends, the largest order $\beta$ of a pole, and the tail: a power $a$ for $x^{-1-a}$, `["log", p]` for $x^{-1}\log^{-p}x$, `between` for log-normal, `exponential`, or `lighter`. *Tame* means, roughly, given by one of the usual formulas on finitely many pieces ([definition](../entries/best-partition.md#setting)).

### Classes for other estimators

Histograms cannot use more smoothness than $H^1$. Kernels, splines, series and [forests](../../forest/README.md) can. So [`classes.tsv`](classes.tsv) has the **Sobolev order** $s^*$: $f\in H^s$ if and only if $s<s^*$.

If $f$ is like $|x-x_0|^e$ at its worst point, up to a smooth function, then $s^*=e+\frac12$, and a jump of the $k$th derivative counts as $e=k$. An end of the domain counts only if $e$ is not a whole number.

| $s^*$ | Worst point | On its domain | Zero outside |
|:--|:--|--:|--:|
| below $\frac12$ | pole | 75 | 75 |
| $\frac12$ | jump | 75 | 342 |
| up to $1$ | sharp cusp or zero, endless zigzag | 27 | 9 |
| up to $2$: in $H^1$, not in $H^2$ | corner | 71 | 18 |
| above $2$: in $H^2$ | jump of $f''$ or later | 93 | 23 |
| $\infty$ | none | 169 | 43 |

* **Two columns.** `sobolev` is for the declared domain. `sobolev_R` is for $f$ on $\mathbb R$, zero outside the domain. That is what an estimator sees that is not told the domain, such as a kernel estimate without a correction at the ends. The counts leave out `trap`.
* **Other columns.** `H2`, whether $s^*>2$. `shape`: uniform, monotone, unimodal or the number of modes, for estimators that use the shape. `logconcave`: whether $\log f$ is concave, which allows a jump to zero at an end. It is judged numerically, and right for the 47 densities made of one formula where the answer is known.
* **$s^*$ and $p^*$ say different things.** $s^*$ is set by the worst point, and it limits estimators with the same smoothness everywhere. $p^*$ is for bins that adapt to the place. One jump gives $s^*=\frac12$, and free bins do not notice it.
* **$s^*$ is about the smallest scales.** `round-u0.4` has $s^*=\frac32$ from a faint corner under a sharp peak. At the steps $2^{-9}$ to $2^{-13}$ it still looks like $2.5$ or more.
* **Checks.** $s^*>1$ agrees with `H1`, $s^*\ge\frac32$ with `S`, and $\frac12-s^*$ with the order of the pole, for all 566 densities. For 54 densities on $[0,1]$, one for each order and first part, the slopes of the $L^2$ norm of fourth differences of $f$ were compared with $s^*$ (`python3 classes.py check`). All approach it, slowly for `round-u0.4` and the narrowest ripple. For the five endless zigzags $s^*$ is a calculation by hand without this check.

### Curves

At $n=10^2,10^{2.5},\dots,10^6$, computed without simulation:

* **$V_n$**: the least mean loss over partitions fixed before the data. On unbounded domains there are finitely many bounded bins, and $H=0$ elsewhere.
* **$E_n$**: a *typical* equal grid. On $[0,1]$ it is the least over $m$ of the average mean loss over $m\le k\le1.2m$ bins. On $\mathbb R$ it is the least over widths of the average over 16 origins, and on $[0,\infty)$ the least over $h$ of the average over widths in $[h/1.2,h]$.
* **$E_n^{\min}$**: the least over single numbers of bins, or widths on $[0,\infty)$. It is the reference for rules that choose the number. At jumps it can be much lower than $E_n$, since [the best number can fit a jump](../entries/roughness.md#2-the-usual-classes-are-steps-on-one-scale).
* **$D_n$**: the best dyadic partition fixed before the data, on $[0,1]$. The reference for dyadic trees.
* **$G_n$**: greedy cuts with $f$ known, stopped at the best moment, on $[0,1]$. The reference for CART.
* **`ratio`**: $V_n$ over its limit $0.8255Jn^{-2/3}$. If $J=\infty$ it is $V_n/M_n$, where $M_n$ gives only the order.
* **The onset**: the least listed $n$ from which on all listed ratios are within 20 percent of $1$.

**A gap in our theory.** For partitions fixed before the data, the limit $0.8255J$ is proved on $[0,1]$ only. On $[0,\infty)$ and $\mathbb R$ it is a **Conjecture** with a [sketch](../entries/oracle-loss.md#open).

**Accuracy.** Integrals: about $10^{-6}$, by double exponential quadrature between the rough points. $V_n$: about $10^{-3}$, by dynamic programming over thousands of edges. $E_n$ and $E_n^{\min}$: about $10^{-3}$ on $[0,1]$ and $\mathbb R$. On $[0,\infty)$ with jumps or narrow bumps about 1 and 3 percent, as the loss then depends on how the width fits them. $D_n$: about $10^{-5}$. $G_n$: 1 percent, and a few percent where two cuts gain nearly the same (`mix-264` at $n=10^3$). Poles with $0.24<\beta<0.25$ or $0.25<\beta<0.26$ are not used, since $J$ or $V_n/M_n$ is out of reach there. Quantiles of log tails are cut at $e^{700}$, see [`tails`](cards/tails.md).

## Coverage

[`cover.py`](cover.py) compares the conditions of our theorems with the numbers. It fails unless

* each theorem has densities from at least two kinds of formulas inside its conditions,
* each condition that can fail alone has a near miss that breaks only this one,
* each density meets the conditions of a theorem with a limit or a rate. "Every $f\in L^2$" does not count. Piecewise constant densities and `trap` are exempt,
* each pair of levels on the [card of the composites](cards/composite.md) has two densities from different families.

[`coverage.tsv`](coverage.tsv) also lists the theorems that are exempt, such as those about one density. Within a series no two densities have all curves and the factor within 5 percent of each other. `build.py` checks this.

## Rules of use

1. Version 1.0 was frozen, with a [hash](VERSION), before any rule was run on the set. The hash covers the densities, the tables, the cards and the code that computes and samples the densities. A study names the version it used. Later changes get a new version and a line in the log. Nothing is removed because of a result.
2. A study reports all densities of its problem, and every exclusion. It averages within a series first. It never averages over the whole set, nor raw losses.
3. Nobody tunes a rule on this set.
4. All rules see the same samples.
5. Conclusions that hang on a threshold, such as the 20 percent in the onset, are also given at half and at double.
6. **Unknown domain.** There are three tracks: the true domain, $\mathbb R$, and the range of the sample. Rules are compared within a track. The price of ignorance is a paired ratio for one rule across tracks.

### New versions

We expect many versions. These rules let old results stand.

1. **A version only adds.** Each later version is a folder with its own densities, rows, tables, cards, code and hash. That hash also covers the hash before it and the code that computes the units.
2. **An id means the same density for ever, and a series never gets new members.** If a density is wrong, its whole series is issued again under a new name, and the old one is listed as withdrawn with the reason. Nothing is withdrawn because of a result.
3. **Wrong numbers for a right density** are corrected in the next version, in a new table. The first case is $\int f^2$, which has seven digits here and about 15 in version 2. The [comparison](../comparison/README.md) already corrects its losses for this.
4. **Samples never change.** Their seeds come from `seed` in [`bench.py`](bench.py): a fixed number, a hash of the density's parts, $n$, and the number of the sample. The number $10001$ names the stream and is not raised with the version. The promise is the same uniform numbers, and samples equal up to about $10^{-10}$, since the quantile functions differ in the last digits between processors.
5. **A study names version and series.** `select` gives version 1 unless asked for more.
6. **Each version is audited** by an agent that did not build it, and frozen by the project owner.

Densities and samples that are used again and again invite tuning. So a claim that one rule is best has to be confirmed on new densities, drawn from a stated law. [`drawn-poles`](v2/cards/drawn-poles.md) is such a law with poles.

## Left out

* **A large random population.** An average over chosen densities depends on who chose them. Only the 28 densities `drawn` in [`natural`](cards/natural.md) come from a stated law.
* Rounded data, real data, and densities outside $L^2$.
* Densities made against one given rule. They come in only if they can be constructed for that rule.

## Versions

| Version | Date | What |
|:--|:--|:--|
| 1.0.1 | 2 January 2027 | Only citations: theorem numbers and links follow the new order of the survey, and the card of `poles` has the rate of the pruned tree, which is now proved. The densities, their code and all numbers are those of 1.0 |
| 1.0 | 2 January 2027 | Frozen by the project owner. Against 0.10 one empty $\rho$ is filled, at a density with a value of about $10^{-14}$ at an end, which was taken for a zero. The separate code of the audit was also run on the new densities, after the agent that made the set had added three kinds of parts to it: integrals, classes, jumps and turns agree. For every fifth of them $V_n$ agrees at $n=10^3$ and $10^5$, and on $[0,1]$ also $E_n$ and $E_n^{\min}$. On $\mathbb R$ and $[0,\infty)$ the equal bins of the new densities have no such check |
| 0.10 | 2 January 2027 | At the wish of the project owner: problems `waves`, `modes` and `natural`, and several poles in `poles`. Nothing was removed. The gamma density was wrong for shapes above about 170, which no density of 0.9 had, and the quadrature now stops if it misses mass. An audit by a second AI agent, with its own code, found errors, which are corrected: $J$, $\Theta$ and $B$ of the endless zigzags, $E_n$ and $E_n^{\min}$ on $[0,\infty)$ for densities with jumps, lists that were cut off, and some numbers on the cards |
| 0.9 | 2 January 2027 | First full set. Five AI agents reviewed two drafts of the plan. Four agents built the series, and a fifth made the core, the composites and the table of coverage |
