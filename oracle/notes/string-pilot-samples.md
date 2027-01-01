# Chords of the taut string on samples: the oracle's constant

*Proof by an AI agent. Another agent refereed it and found no false step. The gaps that it named are filled below. Not in Lean, apart from a variant ([section 7](#7-the-rule-in-lean)), and no human has checked it. It rests on the theorem in [taut-string-limit.md](taut-string-limit.md), which is verified in Lean, and on steps of its written proof, which were refereed only.*

[string-pilot.md](string-pilot.md) averages the slope of the string over $k$ of its own bins and fits a histogram to the result. In the local model the loss tends to the oracle's as $k\to\infty$. Here is the same for samples. No mixing is used.

**This is not the first such result here, and not the strongest.** [string-slope.md](string-slope.md) has a rule from the same idea: average the string over $2k+1$ of its own bins, and use the result to place new cuts. Its theorem is verified in Lean, holds for every density in $H^1[0,1]$ including flat stretches, and gives $k$ explicitly, for example $n^{1/6}$ rounded. This note was written without knowledge of it. The bound on the number of short bins in section 4 also has a counterpart there (`runs_event`). What is different here: the average gives a density instead of a slope, the slope comes from the string alone without a second look at the sample, and there is no cap on the bins and no added standard error. The two are compared in [string-pilot-k.md](string-pilot-k.md).

## 1. The theorem

$f\in H^1[0,1]$ is a piecewise monotone density with $f'\ne0$ almost everywhere. The tube has $n^{2/3}\varepsilon_n\to\infty$ and $\varepsilon_n=O(n^{-1/2})$. $S$ is the string and $s=S'$. Write $\delta=n^{-1/3}$ and $\Gamma=F_n-F$. (In taut-string-limit.md the letter $\delta$ is a fixed radius. Here that radius is $\delta_0$.)

**The pilot.** Take the slope of $S$ over every run of $k$ consecutive bins, put it at the midpoint of the run, and join the points by straight lines. Call this $g_k$. It may be completed in any measurable way near the ends, and at peaks and dips. The only condition is that between the midpoints of two neighbouring full runs without a change of direction no other point is added. If the string has fewer than $k$ bins, put $g_k=s$. Then keep it close to the string:
$$g_{k,A}(x)=\min\{\max\{g_k(x),\,s(x)-A\delta\},\,s(x)+A\delta\}.$$

> **Theorem.**
> $$\lim_{A\to\infty}\ \limsup_{k\to\infty}\ \limsup_{n\to\infty}\ n^{2/3}\,\mathbb E\int(g_{k,A}-f)^2=0 .$$
> So there are $k_n\to\infty$ and $A_n\to\infty$, that may depend on $f$, for which the pilot has error $o(n^{-2/3})$ in mean. A histogram $\widehat H$ fitted to this pilot (measurably, and within $o(n^{-2/3})$ of the best squared distance) has the oracle's limit
> $$n^{2/3}\,\mathbb E\int(\widehat H-f)^2\to C\int(f|f'|)^{2/3}.$$

*The sequences.* For each $j$ choose $A_j\ge j$ and then $k_j\ge j$ with limsup in $n$ below $1/j$, and then increasing $n_j$ such that the scaled error is below $2/j$ for $n\ge n_j$. Use $(k_j,A_j)$ for $n_j\le n<n_{j+1}$.

*The histogram.* The second part follows from the first by the theorem on pilots ([pilot-averaging.md](pilot-averaging.md), free knots, [Lean](../lean/SharpRisk/Pilot.lean)). It allows signed pilots from the same sample and needs three things. (i) *The pilot is measurable in the sample and $x$ together.* The string is, by `taut_string_rule`. There are finitely many possible sets of knots among the ordered observations. Each is taken on a measurable event, and there $g_k$ is an explicit function of the knots, the values of $S$ and $x$. For samples with ties, and for the finitely many $n$ for which the string may not exist, let the pilot be $0$. (ii) *It is in $L^2$ for every sample.* It is within $A\delta$ of the step function $s$. (iii) *Its loss is integrable for large $n$.* The loss is at most $2\int(s-f)^2+2A^2\delta^2$.

 Peaks, dips and corners are allowed. Flat stretches are not.

## 2. Reduction to one point

Moving two numbers into the same interval does not increase their distance. So with $a=|s-f|$
$$|g_{k,A}-f|\le\min(|g_k-f|,2A\delta)+(a-A\delta)_+ .\tag{1}$$

**The second term.** $(a-c)_+^2\le a^2-\min(a,c)^2$. By the theorem on the string $n^{2/3}\mathbb E\int a^2\to G\int(f|f'|)^{2/3}$. For almost every $x$, $n^{1/3}(s-f)(x)$ converges in law to $(4f|f'|)^{1/3}Z$ (formula (3) there), so by Fatou
$$\liminf_n\,n^{2/3}\,\mathbb E\int\min(a,A\delta)^2\ge\int\mathbb E\min\{(4f|f'|)^{2/3}Z^2,A^2\}\,dx .$$
As $A\to\infty$ the right side increases to the same limit $G\int(f|f'|)^{2/3}$. So the second term vanishes in the limits $n\to\infty$, $A\to\infty$, whatever $k$ is.

**The first term** squared, times $n^{2/3}$, is at most $4A^2$. So with $u=n^{1/3}|g_k-f|$
$$\mathbb E\int\min(u,2A)^2\le\eta^2+4A^2\int P(u(x)>\eta)\,dx .$$
Use Fatou's lemma for the limsup in $n$, dominated convergence in $k$, and then $\eta\to0$. With $(u+v)^2\le2u^2+2v^2$ for the two terms in (1), the theorem follows from:

> **Proposition.** For almost every $x$ and every $\eta>0$
> $$\lim_{k\to\infty}\limsup_{n\to\infty}P\bigl(n^{1/3}|g_k(x)-f(x)|>\eta\bigr)=0.$$

This is where the clipping helps. Convergence in probability at a point is enough. Large errors at peaks, at the ends, or from unlucky runs do not have to be bounded.

## 3. The string near a point

Fix $x$ in the interior of a monotone piece, with $f$ differentiable at $x$ and $f'(x)\ne0$. Almost every $x$ is of this kind. Then $f(x)>0$. By reflection let $\theta=f'(x)>0$. Now steps 1 to 5 in section 5 of taut-string-limit.md apply with upper and lower exchanged, and least concave majorants replaced by greatest convex minorants. Write $V_K=[x-K\delta,x+K\delta]$. "Likely" means: with limsup in $n$ of the probability of failure as small as we like, if the constant named last is large.

**(a)** *For fixed $M$ and large $K$ it is likely that $S$ on $V_M$ is the greatest convex minorant of $F_n(\cdot-)$ on $V_K$, raised by $\varepsilon$.* Step 2 there excludes vertices of the wrong kind in $V_K$. We also need steps 1 to 4 for the bins that contain $x'=x\pm2M\delta$ in place of $x$.

*Step 1.* If the bin with $x'$ is longer than a fixed $\eta$, $S$ is linear on an interval of length $\eta/2$ with end $x'$. The distance of $F$ from the linear functions there converges to its value for $x'=x$, since $F$ is continuous, and that is positive. But $\sup|S-F|\le\varepsilon+\sup|\Gamma|\to0$ in probability.

*Steps 2 and 3.* The curvature bound (4) there holds with the same constant if $|c-x|\le2\max(\alpha,\beta)$, since the error term is then at most $\frac{6\theta}{100}\max(\alpha,\beta)$. A bin with $x'$ of length at most $8M\delta$ has its ends in $V_{10M}$, where vertices of the wrong kind are excluded already. Let it be longer, and at most $\delta_0$. If $c$ is one of its ends, $\max(\alpha,\beta)\ge8M\delta$ and $|c-x'|\le\max(\alpha,\beta)$, so $|c-x|\le\frac54\max(\alpha,\beta)$. If $c$ is its midpoint and $\ell$ its length, $|c-x|\le\frac\ell2+\frac\ell4<2\cdot\frac\ell2$. The windows $D_{2\beta}(x)$ and $D_\ell(x)$ become $D_{4\beta}(x)$ and $D_{2\ell}(x)$.

So both bins are likely to have length at most $K\delta/2$ and both ends of the right kind, and between their outer ends the argument of step 4 applies.

**(b)** *On $V_M$ the rescaled string $n^{2/3}\bigl(S(x+\delta t)-S(x)-\delta f(x)t\bigr)$ converges in law, uniformly, to $\widehat Y(t)-\widehat Y(0)$.* Here $\widehat Y$ is the greatest convex minorant on $\mathbb R$ of $Y(t)=\sqrt{f(x)}\,W(t)+\frac\theta2t^2$. This is step 5 with (a).

Consequences for fixed $k$:

* **(c)** *It is likely that $S$ has at least $k+2$ vertices in $V_K$ on each side of $x$, for large $K=K(k)$.* $\widehat Y$ has infinitely many vertices on both sides. If convex functions converge uniformly and the limit has a vertex at $t$, the approximating piecewise linear ones have vertices near $t$.
* **(d)** *It is likely that the bin with $x$ is shorter than $L\delta$, for large $L$.* This is step 3.
* **(e)** *It is likely that $|s-f(x)|\le\Lambda\delta$ on $V_M$, for large $\Lambda$ depending on $M$.* Slopes of a convex function on $V_M$ are bounded by its difference quotients on $V_{2M}$, and these converge by (b).

## 4. There are not too many bins

**Lemma 1.** Let $X_{(1)}<\dots<X_{(m)}$ be the order statistics of $m$ independent uniform points, and $D_i$ their $m-1$ spacings. Consider the greatest convex minorant of the points $(X_{(i)},i-1)$. For an interval $A$, the mean number of its edges for which the mean of the spacings on the edge is in $A$ equals
$$\sum_{j=1}^{m-1}\frac1j\,P\Bigl(\frac{D_1+\dots+D_j}j\in A\Bigr).$$

*Proof.* The spacings are exchangeable, and almost surely different sets of them have different means. Condition on the values $\{D_i\}$ and put them in random order. Fix a set $B$ of $j$ of the values, with mean $\mu$. When is $B$ the set of spacings on an edge? Take any order of the other $m-1-j$ values. $B$ must be inserted as a block. Seen from a line with spacing $\mu$ per step, the path of the others has a unique place where the points are furthest to the right, and the block must go exactly there. Inside the block the points must stay to the left of the chord. This holds for exactly one of the $j$ rotations of each cyclic order, so for $(j-1)!$ orders. In total these are $(m-1-j)!\,(j-1)!$ of the $(m-1)!$ orders. Sum over the $\binom{m-1}j$ sets $B$: the number is $\frac1j$ times the mean over $B$ of $\mathbf 1\{\mu\in A\}$. $\square$

(This is a case of a known fact: the edges of the minorant of a walk with exchangeable steps are distributed like the cycles of a random permutation. A numerical check is in [faces.py](../sim/stringpilot/faces.py).)

**Lemma 2.** *For every $M$, $\ \lim_{k\to\infty}\limsup_nP(S\text{ has at least }k\text{ bins inside }V_M)=0$.*

*Proof.* Work on the events in (a) and (e). Then $S-\varepsilon$ is convex on $V_M$, lies below all the points $(X_i,F_n(X_i-))$ with $X_i\in V_M$, and passes through them at its vertices. Almost surely no three of these points are on a line. So every bin of $S$ inside $V_M$ is an edge of the minorant of these points, with a slope in $[f(x)-\Lambda\delta,f(x)+\Lambda\delta]$. Let $N$ be the number of such edges.

*Uniform points.* Given that $m$ observations are in $V_M$, suppose first that they are uniform there. The slope of an edge is $1/n$ over its mean spacing. So the mean spacing is in an interval $A$ of length at most $C\Lambda\delta/n$, where $C$ depends on $f(x)$ only. The sum of $j$ spacings, divided by $2M\delta$, has the Beta law with parameters $j$ and $m+1-j$. Its density is $m$ times a binomial probability with $m-1$ trials, and at most $Cm/\sqrt{j\wedge(m+1-j)}$. It is likely that $m\le CMn\delta$. Then the probability in Lemma 1 is at most
$$\frac{Cm}{\sqrt{j\wedge(m+1-j)}}\cdot\frac{j|A|}{2M\delta}\le\frac{C\Lambda\delta\,j}{\sqrt{j\wedge(m+1-j)}},$$
and
$$\mathbb E_{\rm unif}N\le C\Lambda\delta\sum_{j<m}\frac1{\sqrt{j\wedge(m+1-j)}}\le C\Lambda\delta\sqrt m\le C\Lambda\sqrt M ,$$
because $\delta\sqrt{n\delta}=1$.

*The true density.* Given $m$, the observations in $V_M$ are independent with density proportional to $f$. On $V_M$, $|f/f(x)-1|\le CM\delta$ for large $n$. So the likelihood ratio $\rho$ to the uniform law has
$$\mathbb E_{\rm unif}\rho^2\le(1+CM^2\delta^2)^m\le e^{CM^3},$$
as $m\delta^2\le CMn\delta^3=CM$. By Cauchy and Schwarz and Markov
$$P(N\ge k\mid m)\le e^{CM^3}P_{\rm unif}(N\ge k)^{1/2}\le e^{CM^3}\Bigl(\frac{C\Lambda\sqrt M}k\Bigr)^{1/2}.$$
Let $n\to\infty$, then $K\to\infty$ (in (a)), then $k\to\infty$, then $\Lambda\to\infty$. $\square$

## 5. Proof of the Proposition

Let $L$ be large. We use these events:

* the bin with $x$ is shorter than $L\delta$ (likely for large $L$, by (d)),
* fewer than $k$ bins are inside $V_{3L}$ (probability tending to one for fixed $L$, as $n\to\infty$ and then $k\to\infty$, by Lemma 2),
* $S$ is a raised convex minorant on $V_K$ and has $k+2$ vertices there on each side of $x$, for some $K=K(k)$ (likely for large $K$, by (a) and (c)).

**The two runs at $x$.** Because of the vertices on both sides, $g_k(x)$ is a weighted mean of the slopes over two neighbouring runs $[a,b]\subset V_K$ of $k$ full bins, whose midpoints are at most $x$ and larger than $x$. The two runs differ by one bin at each end. If $x$ is not in one of them, it is in the bin next to it. So each run is within $L\delta$ of $x$.

**They are long.** A run shorter than $L\delta$ would be inside $V_{2L}$, and $V_{3L}$ would hold $k$ bins. So $b-a\ge L\delta$.

**Their error is small.** All ends are vertices of the same kind, so $S(b)-S(a)=F_n(b-)-F_n(a-)$, and the slope over the run is
$$\frac1{b-a}\int_a^bf+\frac{\Gamma([a,b))}{b-a}.$$
As $K$ is fixed and $f$ is differentiable at $x$, the first term is $f(x)+\theta(\frac{a+b}2-x)+o(\delta)$, uniformly over $V_K$. The weights are those of linear interpolation at $x$ between the midpoints, so the terms with $\theta$ cancel. For the second term let $r=\max(|a-x|,|b-x|)$. Then $r\le(b-a)+L\delta\le2(b-a)$ and $r\ge(b-a)/2\ge L\delta/2$. So
$$\frac{|\Gamma([a,b))|}{b-a}\le\sup_{r\ge L\delta/2}\frac{2D_r(x)}r ,$$
with $D_r$ as in taut-string-limit.md, section 2. By (N) there, summed over dyadic $r$, the square of the right side has mean at most $C/(nL\delta)=C\delta^2/L$. This bound does not depend on $k$ or $K$.

So outside events of small probability $n^{1/3}|g_k(x)-f(x)|\le O_P(L^{-1/2})+o(1)$. Let $n\to\infty$, then $K\to\infty$, then $k\to\infty$, then $L\to\infty$. $\square$

## 6. What is not covered

* **The speed of $k_n$.** The sequences exist but may depend on $f$. The argument gives no rule for them. Rules that use the data are tried in [string-pilot-k.md](string-pilot-k.md). For smooth $f$ the balance in [string-pilot.md](string-pilot.md) suggests $k\asymp n^{2/15}$, and the condition for a small bias suggests that anything much smaller than $n^{1/6}$ works.
* **Flat stretches.** There the bins are long, and runs reach into places where $f$ is different. The clipping bounds only the distance to the string, by $A\delta$. One would use the string itself there.
* **The clipping.** It was not used in the simulations. With $A\to\infty$ it matters only for rare large errors. We do not know whether it can be dropped.
* **Finite $n$.** The simulations show slow convergence, and a kernel estimate with cross-validated width does as well or better for $n\le10^5$.

## 7. The rule in Lean

**Lean** for piecewise smooth densities ([`lines_rule`](../lean/StringLines/Risk.lean)). This is a variant of the pilot above, with explicit $k$ and no closeness condition.

**The rule.** Let the tube have radius $r/\sqrt n$ with $r>0$.

1. Average the string over every run of $k$ neighbouring bins and place the average at the midpoint of the run.
2. Join two neighbouring averages by a straight line if the string turns the same way at all knots from two bins before to two bins after them, and if the $k+1$ bins are together at most $d_n$ long. Elsewhere keep the slope of the string.
3. Cut the result to $[0,\sqrt n]$ and fit the best histogram to within $o(n^{-2/3})$.

**The theorem.** Let $k/(\log n)^3\to\infty$, $k(\log n/n)^{1/3}/d_n\to0$ and $n^{2/3}d_n^3\to0$, for example $k=\lceil n^{1/10}\rceil$ and $d_n=(n+1)^{-9/40}$ ([`tenth_window`](../lean/StringLines/Zeros.lean)). Then one measurable rule of this kind has the constant $C$ for every piecewise monotone density in $H^1[0,1]$ that meets two conditions. Outside a finite set $f'$ exists, is bounded and is Lipschitz between the points of the set, with one constant. And $f'\ne0$ almost everywhere.

So peaks, dips and corners are allowed, and the density may be zero at some points. If $f'$ has finitely many zeros, piecewise monotone and $f'\ne0$ almost everywhere follow ([`finite_zeros`](../lean/StringLines/Zeros.lean)). An [example](../lean/StringLinesCheck.lean) is $f=6x(1-x)$.

**The idea.**

* Near a point with $f'\ne0$ the string turns one way and its bins have length $O((\log n/n)^{1/3})$, so the lines are used there for large $n$ ([`block_near`](../lean/StringLines/Lines.lean)). All corners of such a stretch lie on one wall of the tube, and the radius cancels in the averages.
* A run of $k$ bins is unlikely where $f$ is nearly constant, and this makes the error of an average $o(n^{-1/3})$ ([`avg_err`](../lean/StringLines/Lines.lean)). The lines remove the first-order bias.
* At every other point the pilot is the string or has a small error, so its risk is at most that of the string plus a small term. The risk of the string converges, so Pratt's lemma gives the limit zero for the integrated risk times $n^{2/3}$.
