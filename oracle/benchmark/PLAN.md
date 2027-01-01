# Plan: a benchmark set of densities

**Status: final draft, 2 January 2027, written by an AI agent. Three AI agents reviewed the first draft and two others the second. One of them built seven of the series as a trial. No human has read this. Nothing is implemented.**

## What it is for

A large set of densities with exact tags, which covers the ground where this project has theorems. The paired study of all rules (F1 in [THREADS.md](../../THREADS.md)) will run on it, and so can any later simulation here. This plan is about densities only. It does not choose the rules to compare.

Decided by Jonas:

* The loss is $\int(H-f)^2$ only.
* The domains are $[0,1]$, $[0,\infty)$ and $\mathbb R$. Rules that do not know the domain may be run too.
* The set is big, below 1000. It keeps to classes that we cover with some result.
* Densities have tags for the problems they serve. There are no small, medium and full versions.
* It is designed for its purpose. It does not extend or contain the sets of Marron and Wand, Jones and Henderson, or anyone else.

## Principles

1. **Every density earns its place by what it tests.** Its entry names the reason. Being well known is not a reason.
2. **Tags are proved or computed, never judged by eye.**
3. **Each problem is an experiment.** One thing moves, and the rest is held as still as possible.
4. **The set is frozen before any rule is run on it.**

## 1. Tags of a density

**Tags belong to a density together with a declared domain.** On $[0,\infty)$ the exponential density is smooth, and on $\mathbb R$ it has a jump.

### Rough points

The basic data of a density are its special points $x_0$. Let $d=|x-x_0|$. On each side either $f\sim c\,d^e$ or $f-c_0\sim c\,d^e$ with $c_0>0$, and the derivatives behave as the formula says: $|f'|\sim|ce|\,d^{e-1}$ and $f''=O(d^{e-2})$.
We store $x_0$, the side, $e$, $c$ and $c_0$. A pole of order $\beta$ has $e=-\beta$, a kink $e=1$, a smooth peak $e=2$. A jump is stored as such. Everything in this table follows by rule, if there are finitely many such points and $f$ is $C^2$ elsewhere, on a bounded domain.

| Property | Holds if |
|:--|:--|
| $f\in L^2$ | all $e>-\frac12$ |
| $J<\infty$ | all $e>-\frac14$ |
| Bounded variation | no pole |
| $f\in H^1$ | no jump, and all $e>\frac12$ |
| Condition (S) of [Theorem 6.1](../survey.md#equal-bins-aic-and-hindsight) | no jump, and all $e\ge1$ |

### Roughness

Let $p^*=\sup\{p:V_p(f^2)<\infty\}$, see [the entry](../entries/roughness.md#setting). On unbounded domains it is taken over bounded intervals. Each point gives a value, and the least one counts:

| Point | $p^*$ | Is $V_{p^*}$ finite? |
|:--|:--|:--|
| Cusp $c_0+c\lvert x\rvert^e$, $0<e<1$, $c_0>0$ | $\frac1{1-e}$ | no |
| Zero $\lvert x\rvert^e$, $0<e<\frac12$ | $\frac1{1-2e}$ | no |
| Jump | $1$ | yes |
| Pole of order $0<\beta<\frac14$ | $\frac1{1+2\beta}$ | no |
| Pole of order $\beta\ge\frac14$ | none: $\int f^4=\infty$, so $V_p(f^2)=\infty$ for every $p$ | |
| Endless wiggles $x^b\sin x^{-a}$ on a positive background, $0<a-b<\frac12$ | $\frac1{1+a-b}$ | no |
| Anything smoother | $\infty$ | |

Wiggles are not in $H^1$ and not of bounded variation, and have $J<\infty$. Those with $a-b\ge\frac12$ have $J=\infty$ and no theorem here, so we leave them out.

$p^*$ does not decide $H^1$: $x^{0.4}$ has $p^*=5$ and is not in $H^1$.

### Numbers from the natural length

Let $\theta=(f'^2/f)^{1/3}$, so the natural length is $\ell=\theta^{-1}n^{-1/3}$ ([survey](../survey.md#1-the-natural-length)).

| Number | Formula | Why |
|:--|:--|:--|
| $J$ | $\int\theta f$ | the least loss is about $CJn^{-2/3}$, with $C\approx0.22$ for the best bins for the sample |
| $\Theta$ | $\int\theta$ | $S_n=\Theta n^{1/3}$ is the number of natural lengths |
| $F$ | $\frac{(\int f'^2)^{1/3}}J=\frac{\lVert\theta(X)\rVert_3}{\lVert\theta(X)\rVert_1}$, $X\sim f$ | the limiting price of equal bins |
| $q$ | $P(f'(X)=0)$ | flat mass. $F\ge(1-q)^{-2/3}$ |
| $u$ | $\int ff'^2/(\int f'^2\int f^2)$ | the constant of cross-validation, [Theorem 6.2](../survey.md#equal-bins-aic-and-hindsight) |
| $\rho$ | $\bigl(\int\frac{f'^2}f/\int f'^2\bigr)^{1/3}$ | AIC aims at $\rho$ times the best number of equal bins ([entry](../entries/regular.md#aic-and-cross-validation)) |
| $s_n$ | $S_n$ over the number of monotone pieces | natural lengths per monotone piece |
| $B$ | $\int(f\lvert f'\rvert)^{1/3}$ | the number of bins, [Theorem 7.1](../survey.md#7-what-the-best-histogram-looks-like) |
| $M_n$ | $\int\min\{f^2,n^{-2/3}(f\lvert f'\rvert)^{2/3}\}$ | the order of the loss when $J=\infty$ |

* *Units.* If $x$ is rescaled by $\sigma$, then $F$, $\Theta$, $q$, $u$, $\rho$ and $B$ stay, and $J$ becomes $J/\sigma$.
* *$F=1$* exactly if $|(\sqrt f)'|$ is constant where $f>0$, as for $3x^2$ and for $12(x-\frac12)^2$.
* *When not defined.* If $f\notin H^1$ we put $\int f'^2=\infty$, and $u$ and $\rho$ are `NA`. Then $F=\infty$ if $0<J<\infty$. If $J$ is $0$ or $\infty$, then $F$ is `NA`. The reason is stored. Whether a number is finite is decided by the rough points, never by numerical integration.

### Other tags

$\min f$. Changes of direction (turns). Number of jumps, and of isolated zeros of $f'$ with their order. Tame or not. Place of each rough point: dyadic, other rational, other. *Tame* means, roughly, given by one of the usual formulas on finitely many pieces ([definition](../entries/best-partition.md#setting)). On unbounded domains the tail: power $a$ for $x^{-1-a}$, heavier than every power ($x^{-1}\log^{-p}x$), between power and exponential (log-normal), exponential, or lighter. The value of $f$ at the ends of the domain.

### Curves over $n$

For $n=10^2,10^{2.5},\dots,10^6$ we store

* **$V_n$**: the least mean loss over partitions fixed before the data. No simulation is needed. On unbounded domains there are finitely many bounded bins, and $H=0$ elsewhere.
* **$E_n$**: a *typical* equal grid. On $[0,1]$ it is the least over $m$ of the mean loss over $m\le k\le1.2m$ bins. On $\mathbb R$ it is the mean over 16 origins, and on $[0,\infty)$ the mean over widths in $[h/1.2,h]$.
* **$E_n^{\min}$**: the least over single numbers of bins. It is the reference for AIC and cross-validation, which choose the number. At jumps the two differ by a growing factor, since [the best number can fit a jump](../entries/roughness.md#2-the-usual-classes-are-steps-on-one-scale).
* **$D_n$**: the best dyadic partition fixed before the data, the reference for dyadic trees.
* **$G_n$**: greedy cuts with $f$ known, stopped at the best moment, the reference for CART.
* **The ratio of $V_n$ to its limit** $0.8255Jn^{-2/3}$, if $0<J<\infty$. If $J=\infty$ we store $V_n/M_n$, where $M_n$ gives only the order.
* **The onset**: the least listed $n$ from which on all listed ratios are within 20 percent of $1$, or "$>10^6$". It is `NA` if $J$ is $0$ or $\infty$.

$E_n/V_n$ is the price of equal bins at $n$. For $f\in H^1$ with $J>0$ its limit is $F$ (times $1.003$ on $[0,1]$, from the mean over $k$). They can differ much: one reviewer's narrow spike of mass $0.001$ has $F=31$ and $E_n/V_n=1.0$ at $n=1000$. In general a bump of mass $m$ has $F\lesssim1.2\,m^{-2/3}$, so a large $F$ from a bump shows only for large $n$.

**A gap in our theory.** For partitions fixed before the data, the limit $0.8255J$ is proved on $[0,1]$ only. On $[0,\infty)$ and $\mathbb R$ we have the limit for the best partition of the sample, but this one is a **Conjecture**. There is a [sketch](../entries/oracle-loss.md#open).

## 2. Problems

Each problem has a **card**: the factor, at least five target values for it, the families (two where the theory allows), what is held fixed and how well, a control, the range of $n$, and the expected result with its theorem or its mark. The card does not give parameters. A program solves for them, and prints how all other tags move along the factor.

**Membership.** One row per density and problem: the role, the name of the series, and the value of the factor. Roles are *series*, *control*, *near miss* and *composite*. A near miss names the one condition it breaks. The rule below must hold for every *series* row, and a test checks that. It does not pull densities in by itself.

| Problem | Factor | Rule and families | Expected |
|:--|:--|:--|:--|
| `equal-vs-free` | $F$ from $1$ to $30$ | $H^1$, $J>0$, $q=0$. A bump, and a monotone smooth step | typical equal bins lose the factor $F$ in the limit |
| `onset` | $s_n$ at $n=1000$, from $0.3$ to $20$. More is impossible here: if $F=1$ and $f$ is monotone, then $\Theta\le12^{1/3}$ | $H^1$, one monotone piece, $F\le1.1$. Includes nearly uniform densities | the ratio to the limit is off by more than 20 percent for $s_n\lesssim5$ |
| `turns` | number of turns, $1$ to $64$ | $H^1$, with $J$, $\Theta$ and $F$ fixed. Waves, and zigzags | the limit comes later with each turn. The taut string loses at each turn |
| `hidden` | width of a local ripple, $1$ to $10$ natural lengths | $H^1$, a smooth background | a pilot misses it |
| `equal-choice` | arm 1: $u$, with $\rho$ near $1$ and $F$ at one level above $1$. Arm 2: $\rho$ from $0.45$ to $1.2$ | $H^1$, (S), $J>0$. Near miss: (S) fails, $\frac12<e<1$ | cross-validation loses $(1+3u)^{-1/2}$ of the hindsight gain ([Theorem 6.2](../survey.md#equal-bins-aic-and-hindsight)). AIC loses the factor $\frac{2\rho+\rho^{-2}}3$ (**Conjecture**) |
| `poles` | $\beta$ from $0.05$ to $0.45$, with $\frac14$ | one pole at a fixed place, on one or two sides, that ends without a jump | [Theorems 5 to 7](../entries/roughness.md#4-the-rate-for-every-tame-density) of the entry. Equal bins have half the exponent for $\beta\ge\frac14$ |
| `roughness` | $p^*$ | $V_n$ matched at $n=10^4$. Cusps, zeros, jumps, poles, wiggles. Near miss of $p^*>\frac23$: a pole with $\beta\ge\frac14$ | the limit for $p^*>\frac23$. Typical equal bins lose the rate if $f\notin H^1$ |
| `jumps` | number of jumps: $1,2,4,8,16$, and their size | at least one jump, Lipschitz elsewhere | free bins do not notice. Typical equal bins lose the rate. The best number of equal bins keeps it with one jump, and loses more with more jumps |
| `flat` | $q$ from near $0$ to $1$. $F$ has to move too | $q>0$. Arm $q=1$: $J=0$, losses and not ratios | false cuts |
| `stationary` | order $2$ or $4$ of $f-f(x_0)$, inflection or peak | $H^1$, $q=0$, $f>0$ there. A small check: higher orders behave like a flat piece | small or no effect |
| `first-cut` | place of a bump of fixed shape, from the middle to the end. Share of the bias that the best cut removes, against the best two: $0.1$ to $0.8$ | $H^1$. $J$, $\Theta$ and $F$ do not move | greedy and CART stop too early. A narrow bump in the middle hides from one cut |
| `few-cuts` | gap in loss between the best and the second best local minimum with $k\le5$ pieces, down to $0$ | $C^1$, $\min f>0$, positive definite second derivative | [Theorem 6.3](../survey.md#a-fixed-number-of-fitted-bins), and what happens at ties |
| `place` | place of one rough point: dyadic, just beside a dyadic point, $\frac13$, $\frac1{\sqrt2}$ | copies that differ only in the place. A jump, and a one-sided pole with $\beta>\frac14$ | dyadic trees lose. Beside a dyadic point the constant of [Theorem 11](../entries/roughness.md#a-floor-by-the-crowd) may be large |
| `tails` | tail power $a$, then $x^{-1}\log^{-p}x$ with $p$ on both sides of $\frac32$ | unbounded domain, tame | the number of bins has order $n^{2/3}$, or $n^{1/p}$ for $1<p<\frac32$. Its [normal limit](../survey.md#how-much-the-number-varies) |
| `domain` | value of $f$ at the end of the domain | the same $f$ under two declared domains | the price of not knowing the domain |
| `trap` | a sequence $f_n$ or a pair | see below | no rule does well |

The constants $0.22$, $0.664$ and $0.8255$ need no densities of their own. They are checked on all densities in $H^1$ with $J>0$ and onset at most $10^4$.

**Levels are set by effect, not by parameter.** For a local feature, its mass is given in expected observations and its width in natural lengths of the background. The reason: many dials are copies of each other. For $1+b(x-\frac12)$ a smaller $b$ acts like a smaller $n$, and the ratio of $V_n$ to its limit is $0.76$, $0.76$ and $0.74$ for $b=0.1$, $0.2$ and $1$ at $b^2n=100$. In the trial series of waves and slopes the ratio depended almost only on $s_n$.

**No padding.** A density leaves if all its curves, *and the factor of its problem*, are within 5 percent of another one's in the same series, unless a theorem needs it.

**Places.** The default place of a feature is $\frac1{\sqrt2}$. At a dyadic point equal bins and dyadic trees hit it by luck, and at $\frac13$ equal bins do. Such places occur only in `place`, and for poles at the end $0$. One-sided poles inside the interval stand at $\frac57$, since Theorem 11 is not known to hold at $\frac1{\sqrt2}$. Every stored number is rational, so the case that Theorem 11 leaves out can only be approached.

### Composites

Real densities have several features at once. Composites cover every possible *pair* of levels of roughness, $E_n/V_n$ at $n=10^4$, $s_n$, flat mass, place and tail, each at least twice and in different families. These are about 200 pairs, and at least 40 densities. Impossible pairs are listed with a proof for these levels. Facts about the limit, such as $F\ge(1-q)^{-2/3}$, prove nothing at $n=10^4$.

### Traps

A trap is a separate type, `sequence`. It must be asked for by name and never enters an average.

* *Families* ([Theorems 4.3 and 4.4](../survey.md#what-is-impossible), 8.5): the result is the worst loss over the family. One member proves nothing.
* *Densities made against a given rule*. At $p=\frac23$ every rule fails for some density, but for another one each time ([entry](../entries/roughness.md#7-is-this-the-largest-class)). They come in only if they can be constructed for that rule.

### Expected size

One reviewer estimates 270 densities: about 200 in the series, 12 further near misses, 50 composites and 4 sequences.

## 3. Building blocks

All densities are mixtures of parts with closed forms for $f$, $f'$ and the distribution function.

| Domain | Parts |
|:--|:--|
| $[0,1]$ | uniform, steps, piecewise linear, one-sided powers $d^e$ with $e>0$, poles and cusps that end without a jump ($d^{-\beta}-1$ on $0<d<1$), raised cosine, slopes $\pm\min(1,d/\delta)^r$, waves, smooth (logistic) step, cut normal and exponential |
| $[0,\infty)$ | Gamma, Weibull, Lomax, log-normal, log-logistic, $(p-1)/(x\log^px)$ on $[e,\infty)$, shifted |
| $\mathbb R$ | normal, Student $t$, Laplace, logistic, generalized normal |
| Any | the parts of $[0,1]$, moved and rescaled |

The rough points of a mixture are merged. If parts cancel at a point, the density is made as one part instead.

Endless wiggles are cut in the code, at 2000 pieces or at double precision. Their tags are those of the endless density. The entry gives the $n$ up to which the cut changes $V_n$ by less than $10^{-4}$, and $J$ includes the missing tail of the sum.

On $[0,\infty)$ and $\mathbb R$ our limit theorems cover bounded variation and $H^1$. Poles are there only for the number of bins, where Gamma densities have a theorem.

## 4. Coverage

A program builds the table of theorems against densities from the tags.

* Each density meets the conditions of a theorem that gives a limit or a rate. "Every $f\in L^2$" does not count.
* Each theorem has densities from two families inside its conditions. For each condition that can fail it has one **near miss** that breaks only that one.
* Exempt are theorems about one density (8.7), about pure powers (8.3), and about sequences or classes (4.3, 4.4, 8.4, 8.5).

## 5. Trust

Our own rules will be run on this set, so a reader has reason to be suspicious.

1. Version 1.0 has the densities, tags, cards, seeds and list of $n$. It is frozen, with a hash, before any rule is run on it. Until then we look only at $f$ and the curves of section 1.
2. Later changes get a new version and a line in a log. Nothing is removed because of a result. Old versions stay runnable.
3. Each card names a rule that is expected to lose. Each of our own rules is expected to lose somewhere.
4. A study reports all densities of its problem, and every exclusion. It averages within a series first. It never averages over the whole set, nor raw losses.
5. Tuning on this set is not allowed.
6. Conclusions that hang on a threshold, such as the 20 percent in the onset, are also given at half and at double.
7. The README begins with what favours us: our classes, our loss, and a known domain.

**Unknown domain.** Three tracks: the true domain, $\mathbb R$, and the range of the sample. Rules are compared within a track. The price of ignorance is a paired ratio for one rule across tracks. The loss always runs over all of $\mathbb R$.

## 6. Computation

* **Integrals.** Double exponential quadrature between rough points, zeros of $f'$ and a few quantiles of each part. A point near a rough point $c$ is given as $(c,d)$ with $x=c+d$, since $x$ alone loses digits: at $c=\frac1{\sqrt2}$ and $\beta=0.24$ the error of $J$ is 61 percent. Aim: $10^{-6}$, checked against closed forms. Poles with $0.24<\beta<0.25$ are not used.
* **$V_n$.** A bin with probability $p$ and width $h$ costs $\frac p{nh}-(1+\frac1n)\frac{p^2}h$, and $V_n$ is $\int f^2$ plus the least sum. Dynamic programming over 8000 to 32000 edges, most of them equally spaced in $\int\theta$. Error about $10^{-3}$ with 7 edges per natural length. A test checks that $V_n$ is at most $E_n^{\min}$, $D_n$ and $G_n$.
* **$D_n$ and $G_n$.** A recursion from the bottom up, and one from the top down.
* **Cost.** Two reviewers measured below 0.3 seconds for $V_n$ per density and $n$. So the whole table takes minutes.
* **Sampling.** A fixed recipe: raw 64-bit integers of PCG64, then the inverse distribution function of a part. In a study all rules see the same samples. NumPy does not promise that its own generators stay the same.
* **Loss of a histogram.** From $\int f^2$ and the distribution function, over the nonempty bins.

**Checks.** The distribution function of each part, applied to its inverse, gives back $u$ within $10^{-13}$. One sampling test per part. $f'$ against differences. The stored exponent of each rough point against the slope of $\log|f'|$ very near it. Integrals in two ways. $V_n$ on two grids. All of it in under a minute, with a separate program for the full table.

## 7. Files

`oracle/benchmark/`: `parts.py`, `tags.py`, `cards/` (one short page per problem), `catalogue.json` (parts, parameters, weights, so that other languages can read it), `members.tsv`, `numbers.tsv`, `build.py`, `test.py`, a gallery, and `README.md`, which replaces this plan. `select(problem, domain, role)` returns the densities. Test vectors of $f$, $f'$ and the distribution function for other languages.

## 8. Order of work

1. Parts, integrals, $V_n$, $E_n$, with tests.
2. The cards.
3. The series, solved from the cards: first on $[0,1]$, then on $[0,\infty)$ and $\mathbb R$.
4. Coverage table, near misses, composites.
5. Gallery and README. A second agent checks by hand the tags of one density per family.
6. Jonas looks. Then version 1.0 is frozen.

## Left out of version 1.0

* **A random population.** An average over chosen densities depends on who chose them. An average over draws from a stated law means something. But the law is a choice that needs its own thought. A sketch: draw $S_n$ first, log-uniform, then the number of features, then the kind, strength and width of each in natural lengths, then a uniform place.
* Rounded data. Any sample can be rounded later.
* Limits at poles on $[0,\infty)$ and $\mathbb R$, and densities outside $L^2$.
* Real data.
