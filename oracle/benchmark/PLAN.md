# Plan: a benchmark set of densities

**Status: second draft, 2 January 2027, written by an AI agent. Three AI agents reviewed the first draft (mathematics, design, numerics). No human has read this. Nothing is implemented.**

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

The basic data of a density are its special points. On each side of such a point $x_0$ it behaves like $c_0+c|x-x_0|^e$. We store $x_0$, the side, $e$, $c$, and whether $c_0=0$. A pole of order $\beta$ has $e=-\beta$, a kink $e=1$, a smooth peak $e=2$. A jump is stored as such. Everything in this table follows by rule, if there are finitely many such points and $f$ is $C^2$ elsewhere, on a bounded domain.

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
| Endless wiggles $x^b\sin x^{-a}$ on a positive background, $a>b\ge0$ | $\frac1{1+a-b}$ | |
| Anything smoother | $\infty$ | |

$p^*$ does not decide $H^1$: $x^{0.4}$ has $p^*=5$ and is not in $H^1$.

### Numbers from the natural length

Let $\theta=(f'^2/f)^{1/3}$, so the natural length is $\ell=\theta^{-1}n^{-1/3}$ ([survey](../survey.md#1-the-natural-length)).

| Number | Formula | Why |
|:--|:--|:--|
| $J$ | $\int\theta f$ | the loss is $CJn^{-2/3}$ |
| $\Theta$ | $\int\theta$ | $S_n=\Theta n^{1/3}$ is the number of natural lengths |
| $F$ | $\frac{(\int f'^2)^{1/3}}J=\frac{\lVert\theta(X)\rVert_3}{\lVert\theta(X)\rVert_1}$, $X\sim f$ | the limiting price of equal bins |
| Profile | quantiles of $\log\theta$ under the weight $\theta f$, minus their median | where the unevenness comes from |
| $q$ | $P(f'(X)=0)$ | flat mass. $F\ge(1-q)^{-2/3}$ |
| $u$ | $\int ff'^2/(\int f'^2\int f^2)$ | the constant of cross-validation, [Theorem 6.2](../survey.md#equal-bins-aic-and-hindsight) |
| $K$ | $\int\lvert f'\rvert^{2/3}$ | few bins (Theorem 2.2) and close pairs (Theorem 8.6) |
| $B$ | $\int(f\lvert f'\rvert)^{1/3}$ | the number of bins, [Theorem 7.1](../survey.md#7-what-the-best-histogram-looks-like) |
| $M_n$ | $\int\min\{f^2,n^{-2/3}(f\lvert f'\rvert)^{2/3}\}$ | the order of the loss when $J=\infty$ |

* *Units.* If $x$ is rescaled by $\sigma$, then $F$, $\Theta$, $q$, $u$ and the profile stay, and $J$ becomes $J/\sigma$.
* *$F=1$* exactly if $|(\sqrt f)'|$ is constant where $f>0$, as for $3x^2$ and for $12(x-\frac12)^2$.
* *When not defined.* $\int f'^2=\infty$ if $f\notin H^1$, and then $F=\infty$. If $J$ is $0$ or $\infty$, then $F$ and the profile are `NA`, with the reason. Whether a number is finite is decided by the rough points, never by numerical integration.

### Other tags

$\min f$. Changes of direction (turns). Number of jumps, and of isolated zeros of $f'$ with their order. Tame or not. Place of each rough point: dyadic, other rational, other. On unbounded domains the tail: power $a$ for $x^{-1-a}$, exponential, or between (log-normal). The value of $f$ at the ends of the domain.

### Curves over $n$

For $n=10^2,10^{2.5},\dots,10^6$ we store

* **$V_n$**: the least mean loss over partitions fixed before the data. No simulation is needed.
* **$E_n$**: the same for equal bins. On $[0,1]$ it is the least over $K$ of the mean over $K\le k\le1.2K$ bins. On $\mathbb R$ it is the mean over 16 origins, and on $[0,\infty)$ the origin is $0$. The reason for the means is jumps: single values of $k$ hit them by luck. The least over single $k$ is stored too.
* **The ratio of $V_n$ to its limit**: $0.8255Jn^{-2/3}$ if $0<J<\infty$. If $J=\infty$ the ratio to $M_n$, and if $f$ is a step function $V_n$ itself.
* **The onset**: the least listed $n$ from which on all listed ratios are within 20 percent of $1$, or "$>10^6$".

$E_n/V_n$ is the price of equal bins at $n$, and $F$ is its limit. They can differ much: a spike with mass $0.001$ and width $10^{-4}$ has $F=31$ and $E_n/V_n=1.0$ at $n=1000$ (one reviewer's number).

**A gap in our theory.** For partitions fixed before the data, the limit $0.8255J$ is proved on $[0,1]$ only. On $[0,\infty)$ and $\mathbb R$ we have the limit for the best partition of the sample, but this one is a **Conjecture** until someone writes the proof. It should be short.

## 2. Problems

Each problem has a **card**: the factor, its levels (at least five), what is held fixed and how well, at least two families where the theory allows, a control, the range of $n$, and the expected result with its theorem. A program prints how all other tags move along the factor.

**Membership.** One row per density and problem: the role (*series*, *control* or *composite*), the name of the series, and the value of the factor. The rule below is necessary, and a test checks it on every row. It does not pull densities in by itself.

| Problem | Factor | Rule | Expected |
|:--|:--|:--|:--|
| `equal-vs-free` | $F$ from $1$ to $30$ | $H^1$, $J>0$, $q=0$. Two families: a spike, and a monotone smooth step | equal bins lose the factor $F$ |
| `onset` | $S_n$ at $n=1000$, from $1$ to $300$ | $H^1$, $F$ near $1.1$. Includes nearly uniform densities | the limit fails for $S_n\lesssim3$ |
| `constants` | different shapes | $H^1$, onset at most $10^4$ | $0.22$, $0.664$, $0.8255$ times $J$ |
| `equal-choice` | $u$, as far as it can move | $H^1$, (S), $J>0$. Near misses: (S) fails, or $\min f=0$ | AIC and cross-validation lose to hindsight |
| `poles` | $\beta$ from $0.05$ to $0.45$, with $\frac14$ | one pole at a fixed place. Arms: one or two sides | rates of [Theorem 8.3](../survey.md#six-limits). Equal bins lose half the exponent for $\beta\ge\frac14$ |
| `roughness` | $p^*$ | matched $V_n$ at $n=10^4$. Cusps, zeros, jumps, poles, wiggles | the limit for $p^*>\frac23$, equal bins lose the rate if not in $H^1$ |
| `jumps` | size and number | at least one jump, Lipschitz elsewhere | free bins do not notice, equal bins do |
| `flat` | $q$ from $0$ to $1$ | $q>0$. Arm $q=1$: $J=0$, losses and not ratios | false cuts |
| `stationary` | order of the zero of $f'$ | $H^1$, $q=0$, $f>0$ there. Inflections and peaks apart | prices per bin |
| `turns` | natural lengths per monotone piece | $H^1$, at least 2 turns | the taut string loses at each turn |
| `first-cut` | share of the bias that one cut removes, against two | $H^1$ | greedy and CART: one cut of a centred bump removes almost nothing |
| `few-cuts` | is the best step function with $k\le5$ pieces unique? | $C^1$, $\min f>0$ | [Theorem 6.3](../survey.md#a-fixed-number-of-fitted-bins), and what happens at ties |
| `hidden` | bends of $1$ to $10$ natural lengths | $H^1$ | a pilot misses them |
| `place` | place of one rough point | copies that differ only in the place. Includes a one-sided pole, $\beta>\frac14$, just beside a dyadic point | dyadic trees, and the case [Theorem 11](../entries/roughness.md#a-floor-by-the-crowd) leaves out |
| `tails` | tail power $a$ | unbounded domain | number of bins |
| `bin-count` | $B$, and $B=\infty$ | tame, not a step function | order $n^{2/3}$, the [normal limit](../survey.md#how-much-the-number-varies) |
| `domain` | value of $f$ at the end of the domain | the same $f$ under two declared domains | the price of not knowing the domain |
| `trap` | a sequence $f_n$ or a pair | see below | no rule does well |

**Levels are set by effect, not by parameter.** Equal steps in $\log S_n$ or in $\log(E_n/V_n)$ at a stated $n$. For a local feature, its mass is given in expected observations and its width in natural lengths of the background. The reason: many dials are copies of each other. For $1+b(x-\frac12)$ a smaller $b$ acts like a smaller $n$, and the ratio of $V_n$ to its limit is $0.76$, $0.76$ and $0.74$ for $b=0.1$, $0.2$ and $1$ at $b^2n=100$.

**No padding.** A density leaves if all its curves are within 5 percent of those of another one with the same problem, unless a theorem needs it.

**Places.** The default place of a feature is $\frac1{\sqrt2}$. At $\frac13$ or a dyadic point equal bins and trees hit it by luck. Such places occur only in `place`, and for poles at the end $0$.

### Composites

Real densities have several features at once. Composites cover every possible *pair* of levels of roughness, $E_n/V_n$ at $n=10^4$, turns per natural length, flat mass, place and tail, each at least twice and in different families. Impossible pairs are listed with the reason. For instance $p^*<2$ forces $F=\infty$, $F<1.5$ forces $q<0.46$, and on $\mathbb R$ every density turns.

### Traps

A trap is a separate type, `sequence`. It must be asked for by name and never enters an average.

* *Families* ([Theorems 4.3 and 4.4](../survey.md#what-is-impossible), 8.5): the result is the worst loss over the family. One member proves nothing.
* *Densities made against a given rule* (at $p=\frac23$): only if they can be constructed for that rule.

Fixed densities that are strange, such as the heavy tails of Theorem 8.4, are ordinary members with the flag "never averaged".

## 3. Building blocks

All densities are mixtures of parts with closed forms for $f$, $f'$ and the distribution function.

| Domain | Parts |
|:--|:--|
| $[0,1]$ | uniform, steps, piecewise linear, one-sided powers with $e>-\frac12$ on an interval, cusps that point up, raised cosine, waves, smooth (logistic) step, cut normal and exponential |
| $[0,\infty)$ | Gamma, Weibull, Lomax, log-normal, log-logistic |
| $\mathbb R$ | normal, Student $t$, Laplace, logistic, generalized normal |
| Any | the parts of $[0,1]$, moved and rescaled |

Endless wiggles are cut in the code, at 2000 pieces or at double precision. Their tags are those of the endless density. The entry gives the $n$ up to which the cut changes $V_n$ by less than $10^{-4}$, and $J$ includes the missing tail of the sum.

On $[0,\infty)$ and $\mathbb R$ our limit theorems cover bounded variation and $H^1$. Poles are there only for `bin-count`, where Gamma densities have a theorem.

## 4. Coverage

A program builds the table of theorems against densities from the tags.

* Each density meets the conditions of a theorem that gives a limit or a rate. "Every $f\in L^2$" does not count.
* Each theorem has densities from two families inside its conditions. For each condition that can fail it has one **near miss** that breaks only that one.
* Exempt are theorems about one density (8.7), about pure powers (8.3), and about sequences or classes (4.3, 4.4, 8.4, 8.5).

## 5. Trust

Our own rules will be run on this set, so a reader has reason to be suspicious.

1. Version 1.0 has the densities, tags, cards, seeds and list of $n$. It is frozen, with a hash, before any rule is run on it. Until then we look only at $f$, $V_n$ and $E_n$.
2. Later changes get a new version and a line in a log. Nothing is removed because of a result. Old versions stay runnable.
3. Each card names a rule that is expected to lose. Each of our own rules is expected to lose somewhere.
4. A study reports all densities of its problem, and every exclusion. It averages within a series first. It never averages over the whole set, nor raw losses.
5. Tuning on this set is not allowed.
6. Conclusions that hang on a threshold, such as the 20 percent in the onset, are also given at half and at double.
7. The README begins with what favours us: our classes, our loss, and a known domain.

**Unknown domain.** Three tracks: the true domain, $\mathbb R$, and the range of the sample. Rules are compared within a track. The price of ignorance is a paired ratio for one rule across tracks. The loss always runs over all of $\mathbb R$.

## 6. Computation

* **Integrals.** Double exponential quadrature between rough points, zeros of $f'$ and a few quantiles of each part. A point near a rough point $c$ is given as $(c,d)$ with $x=c+d$, since $x$ alone loses digits: at $c=\frac1{\sqrt2}$ and $\beta=0.24$ the error of $J$ is 61 percent. Aim: $10^{-6}$, checked against closed forms. Poles with $0.24<\beta<0.25$ are not used.
* **$V_n$.** A bin with probability $p$ and width $h$ costs $\frac p{nh}-(1+\frac1n)\frac{p^2}h$, and $V_n$ is $\int f^2$ plus the least sum. Dynamic programming over 8000 to 16000 edges, most of them equally spaced in $\int\theta$. Error about $10^{-3}$ with 7 edges per natural length. A test checks $V_n\le E_n$.
* **Cost.** One reviewer measured below 0.3 seconds per density and $n$, and estimates half an hour for 1000 densities on one core.
* **Sampling.** A fixed recipe: raw 64-bit integers of PCG64, then the inverse distribution function of a part. NumPy does not promise that its own generators stay the same.
* **Loss of a histogram.** From $\int f^2$ and the distribution function, over the nonempty bins.

**Checks.** $|F(F^{-1}(u))-u|<10^{-13}$ for each part, and one sampling test. $f'$ against differences. The stored exponent of each rough point against the slope of $\log|f'|$ very near it. Integrals in two ways. $V_n$ on two grids. All of it in under a minute, with a separate program for the full table.

## 7. Files

`oracle/benchmark/`: `parts.py`, `tags.py`, `cards/` (one short page per problem), `catalogue.json` (parts, parameters, weights, so that other languages can read it), `members.tsv`, `numbers.tsv`, `build.py`, `test.py`, a gallery, and `README.md`, which replaces this plan. `select(problem, domain, role)` returns the densities. Test vectors of $f$, $f'$ and the distribution function for other languages.

## 8. Order of work

1. Parts, integrals, $V_n$, $E_n$, with tests.
2. The cards, before any density is chosen.
3. Series for the problems on $[0,1]$, then on $[0,\infty)$ and $\mathbb R$.
4. Coverage table, near misses, composites.
5. Gallery and README. A second agent checks by hand the tags of one density per family.
6. Jonas looks. Then version 1.0 is frozen.

## Left out of version 1.0

* **A random population.** An average over chosen densities depends on who chose them. An average over draws from a stated law means something. But the law is a choice that needs its own thought. A sketch: draw $S_n$ first, log-uniform, then the number of features, then the kind, strength and width of each in natural lengths, then a uniform place.
* Rounded data. Any sample can be rounded later.
* Limits at poles on $[0,\infty)$ and $\mathbb R$, and densities outside $L^2$.
* Real data.
