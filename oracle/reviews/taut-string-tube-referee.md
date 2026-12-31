# Referee report on taut-string-tube.md

*Written by an AI agent, not the author of the note. No human has read this. Version read: the working copy that became commit af1dea3d. The remark on the table of bounds in section 9 was added after I read it. Points 1 to 8 have since been worked into the note. The simulation in point 1 was repeated with [another program](../sim/tautstring-tube/grid.R).*

## Verdict

**Theorems 1 and 2 are correct. Theorem 3 is false as it is stated, and correct for `pmden` without its grid step.** The grid step is in the source, and the note mentions it only after the proof (point 1). I found no wrong lemma and no counterexample to a lemma. Lemma F holds. Its proof needs four short additions (points 3 and 4).

| Statement | Verdict |
|:--|:--|
| Theorem 1 | Correct. One constant in (e) depends on $x$, and the rate $K^{-3/2}$ there is not proved. The conclusion holds (point 2) |
| Corollary 1, parts 1 and 2 | Correct |
| Proposition 1 | Correct for the program without the grid step |
| Theorem 2, inequality (1) | Correct |
| Lemmas A, C, D, E | Correct |
| Lemma B | Correct. One count is $2N+2$, not $N+2$ (point 6) |
| Lemma F | Correct after the additions in points 3 and 4 |
| Theorem 3 | False for the program as distributed. Correct without the grid step |
| What is said about the source | Correct up to points 1 and 5 |

## Points, in order of severity

**1. (Error in the statement) Theorem 3, and section 1, "So `pmden` has the constant $G$ too".** `R/pmden.R` tests `min((x[-1]-x[-nsamp])/(x[nsamp]-x[1])) < 1e-14`. If this is true, it replaces the sample. It cuts the line into cells $[k\delta,(k+1)\delta)$ with $\delta=\operatorname{mad}(x)/1000$, and spreads the observations of each cell evenly over the *whole* cell. This is a step of the program, not a rounding error. So "in exact arithmetic" does not remove it. The expected number of such pairs is about $10^{-14}n^2\int f^2$, so for $n\to\infty$ the step is taken with probability tending to one.

After the step the constant is not $G$, for any $f\in\mathcal L$. Let $\bar f$ be the step function with the averages of $f$ over the cells, where $f=0$ outside $[0,1]$. The altered $\bar F$ has slopes within $O_P(n^{-1/2})$ of $\bar f$ inside the cells, and bounded slopes between them. As $\bar F$ itself is in the tube, $\int s^2\le\int\bar F'^2\to\int\bar f^2$. The string tends to $\int\bar f$ uniformly, so $s\to\bar f$ in $L^2$. The same holds for $g$. Inside a cell a share is an average of slopes of $\bar F$. The finitely many bins across an edge of a cell are short, or have $g-s\to0$. So $\int(g-f)^2\to\int(\bar f-f)^2>0$, and $n^{2/3}\int(g-f)^2\to\infty$.

The last cell matters most. It reaches beyond $1$, and the observations in it are spread over all of it. If its share in $[0,1]$ is $\varphi$, this costs about $f(1)^2\varphi(1-\varphi)^2\delta$, which is of order $\delta$ and not $\delta^2$.

*Simulation* (own script), $f=\frac12+x$, radius $1.137\,n^{-1/2}$, no squeezing, three samples each, loss in units of $Jn^{-2/3}$:

| $n$ | without the step | with the step |
|---|---|---|
| $10^6$ | 0.72, 0.80, 0.87 | 0.72, 0.79, 0.87 |
| $10^7$ | 0.77, 0.93, 0.83 | 1.00, 1.01, 0.96 |
| $2.5\cdot10^7$ | 0.83, 0.80, 0.79 | 0.92, 9.8, 9.0 |

At $n=10^6$ no gap was below the bound, and I applied the step by hand. At $2.5\cdot10^7$ all three samples have a gap below $10^{-14}$, so the program would take the step.

*Repair:* say in Theorem 3, Proposition 1 and section 1 that $g$ is the output *without the grid step*, and list the step in section 4 with the other steps. State that with the step the theorem is false. The sentence "the theorem ignores it" at the end of section 6 is too weak.

**2. (Gap, small) Theorem 1, step (e), "the last term has $\limsup$ at most $CK^{-3/2}$ in mean".** The bound $\limsup_nP(\mathcal G_K(x)^c)\le CK^{-3}$ in (d) has a constant $C=C_x$. It comes from $c_1=|f'(x)|/4$ and grows without bound where $f'(x)\to0$. Nothing shows that $(1+\mu)^{2/3}C_x^{1/2}$ is integrable. *Repair:* use $P\le1$ also. For fixed $K$, dominated convergence in $n$ gives a $\limsup$ of at most
$$C\int_{f'\ne0}(1+\mu(x))^{2/3}\min(1,C_xK^{-3})^{1/2}\,dx,$$
and this tends to $0$ as $K\to\infty$, again by dominated convergence, since $C_x<\infty$ for almost every $x$. The theorem needs no rate. In (d) and (f) write $C_x$.

**3. (Gap, small) Lemma F, (∗), "whatever the present global radius".** Lemma A needs $e_i\le Cn^{-1/2}$. The start value $\frac12$ is excluded only by Proposition 1. *Repair:* say that with probability tending to one the radius $\frac12$ is left in the first step. Squeezing happens only if no bound is exceeded, so it never happens at $\frac12$. After that $c_-=c_{19}$ and $c_+=c_1$. Say also that "squeezed" in Lemma A then implies "in $U$ or an end".

**4. (Gaps, small) Lemma F, three facts that are used and not said.**

* *$S$ is increasing.* "Their hull has $S$-mass less than $1/n$" and the picture of cells need this. It is true. On the bin with the smallest slope the left end is $x_1$ or a lower vertex, and the right end is $x_n$ or an upper vertex. So $S(b)-S(a)\ge\bar F(b)-\bar F(a)>0$. This uses $e_1=e_n=0$.
* *"$\mathcal C$ meets the hull of $U$ in one window".* Two windows must be excluded. Outside the intervals of (∗) $s\ge f/4$. Between two windows these intervals are absent and the distance is at least $n^{-1/4}$. So the $S$-mass between them is at least $c\,n^{-1/4}>1/n$.
* *"So they fall into classes in which any two overlap".* Overlap is not transitive in general. Here it is: if $A$ meets $B$ and $B$ meets $C$, then $A$ and $C$ are at most $CK\log n/n<2n^{-1/4}$ apart, and by event 1 they have a common observation.

**5. (Wrong details about the program, no effect on the proof) Section 4.**

* *"both neighbours of a run of at least $L_n$ empty cells".* This fails for a run between $x_{n-1}$ and $x_n$. `denlocal.f` has `IF(I.EQ.N) RETURN` before it counts such a run to the end.
* *"the first observation is left out and the next one after the cell is squeezed".* This fails for the cell that contains $x_n$. There `I` is not moved on, and the cell itself is marked.
* *"all intervals of $\sqrt n$ observations"* (paper). Section 5.3 of the paper says "all intervals of length at most $\sqrt n$".

**6. (Slip) Lemma B, "That is at most $N+2$ more".** The intervals $[y,z]$ of two dips can share an end, so one squeezed observation can spoil two dips. Extremal bins at the ends of the sample are not dips. Write $2N+2$ per piece. The lemma has a constant $C$ and does not change.

**7. (Simulation) The study is not `pmden` at large $n$ on $[0,1]$.** `tube.R` omits the grid step, and the note does not say so in section 4. In R, `runif` has about $2^{32}$ values. So ties appear long before $n=10^7$: in about $5$, $70$ and $100$ percent of the samples for $n=2\cdot10^4,10^5,10^6$. With a tie the real program takes the grid step. I compiled the four source files and compared them with `tube.R` on 324 samples. 322 agree in knots, radii and heights. The two others, `linear` and `wave1` at $n=20000$, have a tie. In one of them `tube.R` squeezes eight observations and the program squeezes none. At $n\le10^6$ the step hardly changes the loss, so the tables are not misleading. *Repair:* one sentence.

**8. (Number) Section 7, "about $0.1$ for the full cells and $0.1$ for the empty ones".** The first is right: $0.08$ to $0.11$. For empty runs $1-\exp(-n(1-e^{-1})e^{-L_n})$ is $0.075,\,0.038,\,0.051,\,0.069$ for $n=10^3,\dots,10^6$. The files study-4 and study-5 have $0.08$ for the four laws on $[0,1]$. Write "$0.04$ to $0.08$". The sum still agrees with "about one sample in five".

**9. (Remark) Lemma D starts late for small radii.** The path $U$ is in the tube once $|\bar\Gamma(l)-\bar\Gamma(x)|\le\varepsilon_1$ on $[l-w,l]$. The ratio of the two sides falls only like $(\log n)^{1/2}n^{-1/8}$. For $f=\frac12+x$ and the radius $0.151\,n^{-1/2}$, $U$ was in the tube in 31, 57, 70 and 100 percent of the samples for $n=10^3,\dots,10^6$. For $1.137\,n^{-1/2}$ it always was. This is no error. It shows that "for large $n$" is not a formality.

## Steps checked and found right

*Theorem 1.*
* (a) $D^\varepsilon$ grows with $\varepsilon$, $R^\varepsilon$ falls. The argument with $x'\to d$ covers the case that $d$ is a vertex, and it is needed, since $d$ runs through an interval. The same holds at $d'$. All bounds in the proof of Lemma 4 of [L] hold with $\varepsilon_+$ and $\bar E$.
* (b) The moments for all $p$, and the part $1+\mu>n$. (c) follows for each $K$, with (b) as the dominating function.
* (d) All bad events are monotone. Step 1 uses $\varepsilon_+$. In step 2 the right side of (5) increases in $\varepsilon$, so (5) for some $\varepsilon$ gives (5) for $\varepsilon_-$ with the same $y,c,z$. This covers cases A and B. The windows shorter than $1/n$ are covered by (S) for $\varepsilon_-$. Step 3 and $\widehat F$ do not contain $\varepsilon$.
* (f) The covariance is $O(n^{-1/3})$. The limits are Gaussian, so they are independent. The case $f'(x)f'(y)=0$ is right, since one limit is $0$. $p=8$ is enough for the products. The two limits ($n$, then $K$) are in the right order.
* (g) Parts (A), (B), (C) of section 6 of [L] with $R$, $\varepsilon_+$ and $M+2\bar E$. The step from $s$ to $h$ needs $\sup_\varepsilon n^{1/3}\|h_\varepsilon-s_\varepsilon\|\to0$ and $\sup_\varepsilon n^{1/3}\|s_\varepsilon-f\|$ bounded, both in $L^2$. Both are there.
* Corollary 1, part 2: with $\varepsilon_-=cn^{-2/3}$ the scaled $\int R^2$ and the part of $\int H^2$ with $1+\mu\le n$ are bounded in $L^2$. All other parts tend to $0$ in $L^1$. So the supremum is uniformly integrable.

*Proposition 1.* An index cannot come back after a reset. A run and a full cell are impossible once the radii are below $1/(8n)$. $K_{50}=5\ge4$. The tolerance `1e-08` does no harm.

*Theorem 2.* The signs in (1) at both kinds of vertices of both strings, the boundary terms, the summation by parts on a piece, $\rho\le\operatorname{TV}(e)$, and the exponents. The noiseless cost $\frac{2^{3/2}}3\theta^{1/2}\delta^{3/2}$, and the measure of the set where $e$ varies.

*Lemma A.* All positions of $a$ and $b$, both signs, and the exception. $|S-\bar F|\le Cn^{-1/2}$ also holds between observations, since both are linear there.

*Lemma C.* All vertices of both strings, and the two ends.

*Lemma D.* The projection inequality. $U\in\mathcal K_2$ needs nothing of the radii in a window except $e_i\ge0$, so windows that are squeezed only in part are covered. The terms $2f(l)D(l)$ and $-2f(r)D(r)$, and $\bar F(W)\le\frac12(E_W+|W|)$. The flanks are disjoint.

*Lemma E.* Bins in a window, bins that are partly in a window, and bins between two windows. The exponents.

*Lemma F.*
* The size of $K_n$. The four probabilities, with disjoint sets of gaps and $T_{n+1}/n\to1$. The union bound in event 3 also when a thin interval has a free length $m$.
* The number of observations, $E_W$ and $|W|$ in the windows.
* Empty runs: without a long gap $s\ge f+c/\log n$ on the gap. So it lies between observations of $U$, and $U$ does not spread.
* Full cells, with the first observation left out and the next one squeezed. $\rho'\le\rho+k$. At least $\frac12(K-k+1)\ge k$ of the last $K$ observations are in one interval, and it is thin. This includes the slow case in which $\mathcal C$ ends at $\rho$ and $\rho$ moves by one place.
* On the left side the first observation of $\mathcal C$ is not squeezed, and the count is the same or better.
* Several full cells in one iteration, since each is compared with the same $U$. Resets, since $U$ contains everything ever squeezed. The contradiction uses the sample only and not the string, so the number of iterations does not matter.

*Uses of [L].* Theorem 1 has the hypotheses of [L]. Theorem 3 uses version P, and Lemma C is the bridge.

*Source.* The bounds and $c_1,\dots,c_{19}$, the greedy metric, the reset, the factor $0.9$, $K_n$ and $L_n$, the two tests on a vector of zeros, and the heights at extremal bins and at both ends of the sample.

*Tables.* Section 5 agrees with vary.csv, section 7 with table.csv.

## Numerical checks (own scripts, not in the repository)

16176 samples with $n$ from $200$ to $20000$, six laws on $[0,1]$ (one piecewise linear with a flat stretch, and the uniform), random tubes with up to 12 jumps, and random windows with radii down to $0.9^{80}$ of the global one. No violations.

| Statement | Checks |
|:--|--:|
| inequality (1) | 16176 |
| $s>0$ | 16176 |
| Lemma D: $\int(s_2-s_1)^2\le\int U'^2-\int s_1^2$ when $U$ is in the tube | 12977 |
| $S(b)-S(a)=\bar F(b)-\bar F(a)\mp(e_a+e_b)$ in Lemma A and (∗) | 470920 |
| $\lvert g-s\rvert=(e_a+e_b)/\lvert I\rvert$ on extremal bins | 280449 |
| $g=s$ on the others | 435540 |

In Lemma D the largest ratio of the left side to $\sum_W(n^{-3/4}+E_W+|W|)$ was $4.5$.

**Does squeezing spread?** Number of observations from the first to the last one squeezed at a place, for `linear`, `wave1`, `wave3` and `peak`. In the last two rows I lowered $K_n$ and $L_n$ to provoke squeezing.

| $n$ | $K$, $L$ | samples | places | median | 99 percent | largest | $(\log n)^3$ |
|---|---|--:|--:|--:|--:|--:|--:|
| $10^4$ | 8, 12 | 6919 | 1338 | 8 | 11 | 43 | 781 |
| $10^5$ | 9, 14 | 769 | 134 | 9 | 10 | 11 | 1526 |
| $10^4$ | 6, 9 | 987 | 11552 | 6 | 38 | 150 | 781 |
| $10^5$ | 7, 10 | 87 | 1918 | 7 | 23 | 43 | 1526 |

So spreading is real but short, and much less than Lemma F allows. At these $n$ the events of Lemma F say little, since runs in the sense of the lemma are common. The simulation supports the lemma and does not test its proof.

## Not checked

* The Lean files. I read [L] and its report, and rederived the parts used here. I did not compare [L] with Lean.
* The literature, except sections 4.2 and 5 of Davies and Kovac (2004). Groeneboom's law and the inequality of Dvoretzky, Kiefer and Wolfowitz are taken as known.
* The heuristics that are marked as such: which of the 19 radii is chosen, "Why not narrower?", and what is said about the tails on the line.
* The simulations study.R and vary.R were not run again. The limit $0.664$ cannot be seen at these $n$.
* The laws on the line, which Theorem 3 does not cover.
* `tautstring.R` of the package could not be downloaded under that name. I wrote the call of the C function from its argument list.
