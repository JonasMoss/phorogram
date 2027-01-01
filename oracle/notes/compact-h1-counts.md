# Occupied counts for arbitrary compact Sobolev densities

Proof for review, independent of the other agent's edits. No Lean claims. Inputs are the uniform tube and crossing lemmas, the deterministic leaf charge and the buffer construction in [count-growth.tex](../note/count-growth.tex). The new part in §§2–3 addresses the nonmonotone case left open in [general-densities.md](general-densities.md). Section 1 gives an alternative upper bound.

Let $f$ be a density in $H^1([0,1])$, using its absolutely continuous representative. Use the empirical bin masses and minimize realized integrated squared error over interval partitions of $[0,1]$. Write $m^\pm$ for the two limiting occupied counts as the optimization tolerance goes to zero at fixed sample. Put $I=\int_0^1(f|f'|)^{1/3}$. Then for absolute $c,C>0$,
$$
 \Pr\{m^-\ge c I n^{2/3}\}\longrightarrow1,\qquad
 \limsup_{n\to\infty} n^{-2/3}\mathbb E\,m^+\le C I.
$$
In particular **every fixed nonconstant density in the class gives order $n^{2/3}$ for both expected counts**. Indeed $I\le\|f'\|_1^{1/3}$ by Hölder, and $I=0$ implies $(f^{4/3})'=0$ a.e., hence $f=1$. For the uniform density $m^-=1$ and $\mathbb E m^+\sim\sqrt{\pi n/2}$ by the [birthday law](step-counts.md).

The lower bound also holds simultaneously for fits within $c_f n^{-3}$ of the infimum, for some positive density-dependent $c_f$ when $I>0$. Strict inequalities suffice throughout. One can first take the minimum count at each strict tolerance and then let the tolerance decrease. This avoids assuming attainment.

## 1. A local upper bound without a lower density bound

For a fixed interval $S$ let $q=P(S)$, $w=|S|$ and $V=\int_S |f'|$. Count occupied bins by their first observation in a partition of the domain into deterministic intervals. The expected contribution assigned to $S$, uniformly as the optimization tolerance decreases, is bounded by
$$
 C\left[\sqrt{nq}+ n^{2/3}(wq V)^{1/3}\right]. \tag{1}
$$
All random bounds below hold simultaneously for all fits with sufficiently small tolerance at fixed $n$. Deterministic dyadic endpoints are almost surely not observations. First split $S$ at its probability median if $q>1/2$. The sum of the square roots increases by at most $\sqrt 2$ and the second terms sum to at most the original second term by Hölder. We can therefore condition a rate-one Poisson process in $z=nF(x)$ on its total count $n$ at bounded cost for nonnegative functionals of increments in $S$.

**One interval with small variation.** Write $a=q/w$, $\lambda=nq$. If $\lambda\le4$, the mean observation count is at most $2\sqrt\lambda$. For $\lambda>4$ suppose $nw V^2\le a$. Then $V/a\le1/\sqrt\lambda$, so $a/2\le f\le 2a$. We claim the bound $C\sqrt\lambda$.

At most two occupied bins cross the ends of $S$. Between the first and last knots inside $S$, if present, compare the fit to the single bin joining them. In probability time let the span have length $b$, and let $W=N-z$ be the centered count, $u=nA-z$ the centered fitted CDF. The energy on the span satisfies
$$
 \int |u'|^2 dz=n\int (H-f)^2/f\,dx
 \le C\left(1+\frac{(\Delta W)^2}{b}\right).
$$
Indeed the chord's bias is at most $wV^2$, and its empirical noise is $(\Delta W)^2/(n^2\cdot\text{physical width})$. A tolerance at most $a/n$ adds only a constant. Use the left counts at the knots. Crucially we will **not** take the supremum of this energy over all span lengths.

Cover spans of length $b\ge1$ by deterministic windows of length comparable to $b$. At scale $s=\lambda 2^{-j}\ge1$, a span with $s/2<b\le s$ fits in two neighboring length-$s$ cells (one cell suffices at depth zero). On each such window $U$ extend $u$ constantly outside the span. Its energy is at most $B_U=C(1+\operatorname{osc}_U(W)^2/s)$, with uniformly bounded moments of every fixed order by the Poisson maximal inequality.

Here is a moment version of the draft's leaf count. On $U$, recursively bisect a cell of energy above one until its length is below two. At depth $i$ at most $1+2B_U$ leaves can be selected. Each gives a count at most $C\sqrt{s 2^{-i}}K_J$ by the tube lemma and first-observation charge, with $\mathbb E K_J^4\le C$ on each deterministic candidate $J$. Only the part inside the span is charged. A leaf with length in $[1,2)$ can use its observation count. For the sum of the selected $K_J$ use
$$
 (1+2B_U)^{3/4}\left(\sum_{J\ \mathrm{candidate}}K_J^4\right)^{1/4}.
$$
Its $L^3$ norm is $O(2^{i/4})$ by Hölder and the ninth moment of $1+2B_U$. Sum the geometric series in $i$ to get a simultaneous bound of $L^3$ norm $C\sqrt s$ for this window. Taking the maximum over at most $2^j$ windows at depth $j$ costs $2^{j/3}$, so summing over $j$ costs at most $C\sqrt\lambda\sum_j2^{-j/6}$. Spans shorter than one are covered by pairs of unit cells, whose maximal observation count has expectation $O((1+\lambda)^{1/3})$ by the third moment. This proves the claim even for arbitrarily close knots.

**Subdivision.** Start with $M=\max(1,\lceil(n w^2 V^2/q)^{1/3}\rceil)$ equal subintervals, skipping $q=0$. Stop whenever $\lambda_J=nP(J)\le4$ or $n|J| V_J^2\le a_J=P(J)/|J|$, otherwise bisect. The deterministic tree is finite since the masses eventually become small. Initial square-root charges sum to at most $\sqrt{Mnq}$. A split parent has $\sqrt{\lambda_J}<n|J|V_J$, and its children's square-root charges sum to at most $\sqrt{2\lambda_J}$. Sum over each generation using $\sum V_J\le V$. The total is bounded by $C(\sqrt{Mnq}+nwV/M)$, giving (1).

For the full interval (1) gives $\mathbb E m^+\le C(\sqrt n+n^{2/3}\|f'\|_1^{1/3})$. For the sharper limsup, first use (1) on a fixed finite equal partition, divide by $n^{2/3}$ and let $n\to\infty$. The remaining sum is the integral of $(\bar f\,\overline{|f'|})^{1/3}$ for cell averages. Refining gives $I$ by differentiation and uniform integrability, since the integrals of the $3/2$ powers are bounded by Cauchy–Schwarz.

## 2. Crossings outside a deterministic exceptional set

Here $N$ has rate $\varepsilon^{-2}$ on $[0,1]$, $Z(t)=\varepsilon N(t)-t/\varepsilon$ and $e(u)=\int|u'|^2$. For every deterministic Borel set $D\subset[0,1]$ put
$$
 B_\varepsilon(D)=\sup_{e(u)\le1}
 \varepsilon\int_D {\bf1}_{|Z(t-)-u(t)|\le\varepsilon}\,dN(t).
$$
Curves are absolutely continuous. The claim needed is, for every $b>0$,
$$
 \lim_{\delta\downarrow0}\limsup_{\varepsilon\downarrow0}
 \sup_{|D|\le\delta}\Pr\{B_\varepsilon(D)>b\}=0. \tag{2}
$$
The supremum over sets is **outside** the probability. A single event working for arbitrary data-dependent null sets would be false. All the estimates use measurable dominating events from finite dictionaries.

**Smoothing.** Let $K(y)=\varepsilon^{-1}(2-|y|/\varepsilon)_+$. For a deterministic real number $q$ put
$$
 S_a(t,q)=\mathbb E[K(Z(t)-q)\mid\mathcal F_{(t-a^2)_+}],\qquad S_0(t,q)=K(Z(t)-q).
$$
Use the explicit Poisson convolution as a function of $q$, then evaluate at $q=u(t)$. No conditional expectation with random future $u$ is used. For $a\ge\varepsilon$ and $t\ge a^2$,
$$
 \sup_q S_a(t,q)\le C/a,\qquad \mathrm{Lip}_q S_a(t,\cdot)\le C/a^2. \tag{3}
$$
Indeed a Poisson mass sequence of mean $\mu=a^2/\varepsilon^2$ has maximum $O(\mu^{-1/2})$ and maximum first difference $O(\mu^{-1})$. These follow by Fourier inversion, integrating $e^{-c\mu t^2}$ and $|t|e^{-c\mu t^2}$ on $[-\pi,\pi]$. The slopes of the translated tent sum two adjacent masses on either side with opposite signs, divided by $\varepsilon^2$. The integer tent half-width in lattice units is important. For earlier times the bound is $C/(\varepsilon+\sqrt t)$ on the value. For $S_0$ use (3) with scale $\varepsilon$.

We show uniformly over curves, with high probability, that the integrals over $D$ of $S_a(t,u(t))-S_{2a}(t,u(t))$ are small and summable at small dyadic scales $a=2^j\varepsilon$. Include $S_0-S_\varepsilon$ as an extra comparison at $a=\varepsilon$. Terms from $t<4a^2$ cost at most $Ca$ by the value bounds. In the following estimates always restrict the time integral to $t\ge4a^2$.

**Localization at a scale.** Fix a small allowed failure probability. Outside an event of at most this probability the draft's tube constant $Q$, $\sup|Z|$ and its oscillation constant are all bounded by a fixed $R$, uniformly in $\varepsilon$. In particular the oscillation over intervals of length $h\ge\varepsilon^2$ is at most $C_R\sqrt h\log(e/h)$ by the dyadic Poisson maximal bound. Write $L_a=\log(e/a)$. For $S_a,S_{2a}$, outside $|Z(t)-q|\le C_R aL_a$ the value is at most $C a^3$ if the constant in the strip is large enough. To see this, the past value $Z(t-a^2)$ or $Z(t-4a^2)$ is also far from $q$. A centered increment over the delay must then exceed a large multiple of $aL_a$. Split the increment into two independent halves. One must exceed half the threshold, with probability at most $C a^4$ by the Poisson exponential inequality. Conditional on that half, convolution with the other half costs at most $C/a$ by the maximum mass bound. The same localization for $S_0$ is immediate.

Divide time into equal cells of length comparable to $w=a^{5/3}$ and set $r=a^{13/12}$. Omit cells where $\operatorname{osc}u>r$. Their total length is at most $Cw^2/r^2=C a^{7/6}$ by disjointness and energy, costing $O(a^{1/6})$ in the integral. On the rest retain only cells meeting the strip $|Z-u|\le C_R aL_a$, allowing left limits. Elsewhere the discarded integral is $O(a^3)$. Each retained cell lies throughout in a tube of width $C_R\sqrt w L_a$ by oscillation. Thus there are at most $C_R a^{-5/6}L_a$ retained cells by the tube lemma. On each retained cell replace $u$ by its left value rounded to mesh $r$, with error at most $2r$. The integral error is $O_R(a^{1/12}L_a+a^3)$ by (3), since the narrower strip enlarged by $2r$ has length $O_R(aL_a)$ and outside it both values are negligible.

The resulting list of cells and constants belongs to a deterministic dictionary of log cardinality at most $C_R a^{-5/6}L_a^2$. Indeed there are polynomially many candidate cells and values in $1/a$, with values bounded by $R+2$. For the selected list the integral of the sum of the two nonnegative smoothed functions over retained cells is $O_R(L_a)$ by the same localization. These assertions are simultaneous over the curves.

**Concentration for the dictionary.** Fix a deterministic list and integrate the difference of the two functions over the retained cells intersected with $D$, using the prescribed constant on each cell. Partition time into intervals of length $4a^2$ and let $X_i$ denote these integrals on the successive intervals (shorten the last). Each is bounded by $Ca$, measurable by the end of its interval, and conditionally centered given the start of the preceding interval by the tower property. Thus odd and even subsequences are separately martingale differences. For the selected lists,
$$
 \sum_i X_i^2\le Ca\sum_i |X_i|\le C_R aL_a.
$$
This is an **observed**, not predictable, sum of squares. For bounded martingale differences $|X_i|\le A$ one has
$$
 \Pr\{|\textstyle\sum X_i|>C(\sqrt{vx}+Ax),\ \textstyle\sum X_i^2\le v\}\le2e^{-x}.
$$
Indeed $e^{y-y^2}\le1+y$ for $|y|\le1/2$, so iterate conditional expectations at either sign of a parameter at most $1/(2A)$ and optimize. Apply this separately to each parity with $v=C_R aL_a$ and $x$ a sufficiently large multiple of $a^{-5/6}L_a^2$. Union bounding the entire dictionary gives, including the approximation errors,
$$
 \sup_{e(u)\le1}\left|\int_D[S_a(t,u(t))-S_{2a}(t,u(t))]\,dt\right|
 \le C_R a^{1/12}L_a^2. \tag{4}
$$
The extra comparison $S_0-S_\varepsilon$ has the same proof. Besides the original failure event for $R$, per-scale failure is at most $\exp(-c_R a^{-5/6}L_a^2)$. Its sum over scales up to $a_0$ tends to zero as $a_0\downarrow0$.

**Jump measure.** We need to transfer the estimate to $\varepsilon^2 dN$. At $a=\varepsilon$ use the same cell dictionary for $K(Z_--u)$. The tube lemma controls both $dt$ and $\varepsilon^2dN$ on the strip. The omitted high-oscillation cells cost $O(\varepsilon^{1/6})$ for both measures, since with probability tending to one every deterministic cell of length comparable to $w=\varepsilon^{5/3}$ has $\varepsilon^2N(\text{cell})\le Cw$ by a Poisson tail and union bound. Rounding costs $O_R(\varepsilon^{1/12})$ using the enlarged strip of width $O(\varepsilon)$. Here no initial interval need be discarded.

For a deterministic list with prescribed values $v$, integrate $K(Z_--v)$ against $\varepsilon^2dN-dt$ on $D$ and the retained cells. Its jumps are bounded by $2\varepsilon$. For every selected list the predictable quadratic variation is at most
$\varepsilon^2\int_{\rm retained} K(Z_--v)^2dt\le C_R\varepsilon$
by the tube lemma. The draft's compensated Poisson Bernstein estimate, union bounded with the same $x$ as above, gives absolute error $O_R(\varepsilon^{1/12} L_\varepsilon^2)$ simultaneously. The use of left limits gives predictability for every deterministic list.

**Conclusion.** Fix a small $a_0$ and telescope (4) up to the largest $a=2^j\varepsilon\le a_0$. At this last scale the time integral over $D$ is bounded by $C(a_0+|D|/a_0)$ by (3) and the early-time bound. Since $\varepsilon^2 K$ dominates $\varepsilon{\bf1}_{[-\varepsilon,\varepsilon]}$, the resulting upper bound on $B_\varepsilon(D)$ is
$$
 C(a_0+|D|/a_0)+C_R a_0^{1/12}\log^2(e/a_0)
$$
up to terms tending to zero. First choose $R$ for the allowed failure probability, then $a_0$ and finally $\delta$. This gives (2). In particular the crossing lemma still gives a fixed positive probability of at least $\beta/(2\varepsilon)$ substantial jumps **outside** any prescribed $D$ of sufficiently small length, simultaneously for all its small curves. Intersect its original event with $B_\varepsilon(D)\le\beta/2$.

## 3. From differentiability to sufficiently many forced bins

Here are the details needed to adapt the [linear proof](../note/count-growth.tex). The point of (2) is to put good derivative control at a **crossing observation**. We never require a whole interval of monotonicity.

**Deterministic selection.** On $\{f>0,\ |f'|>0\}$ use points of ordinary differentiability. Classify them by dyadic ranges $[f_0,2f_0)$, $[g_0,2g_0)$ for $f,|f'|$ and by derivative sign. Fix a small absolute $\eta>0$ as specified below. Choose finitely many classes, a common $h_0>0$ and disjoint compact subsets $G$ of the classes in $(0,1)$ carrying at least half the integral $I$, with
$$
 |f(y)-f(x)-f'(x)(y-x)|\le\eta g_0|y-x|
 \quad(x\in G,\ |y-x|\le h_0). \tag{5}
$$
This follows by differentiability, increasing the cutoff on the reciprocal radius, and inner regularity. Shrink $h_0$ to ensure $f_0/2\le f\le3f_0$ on each neighborhood. We can reflect for negative slopes, or reverse the direction of each profitable cut. Either left or right count conventions at observation endpoints work.

With probability tending to one, no bin meeting a shrinking neighborhood of $G$ has length $\ge h_0/2$ in the near minimizers considered here. Indeed it would contain a segment of length $h_0/10$ on one side close to a point of $G$. On this segment any constant has squared loss at least $c g_0^2 h_0^3$ by (5) and the distance of a linear function from the constants. This contradicts $L_*=o_P(1)$ by the regular comparator. Only finitely many classes are involved.

**Blocks.** In each class put
$$
 \ell=(f_0/(ng_0^2))^{1/3},\quad M=nf_0\ell,\quad
 t=nF/M,\quad Z=(nP_n-nF)/\sqrt M,\quad u=(nA-nF)/\sqrt M .
$$
Subtract common offsets at the block origin. On a neighborhood of $G$ the change of coordinate is comparable to $dx/\ell$, and the energy in $t$ is $n\int(H-f)^2/f$. The Poissonized process has rate $M$ and jump size $1/\sqrt M$.

Use the fixed-length blocks of the draft, with two buffers of length $4L_0$, a crossing interval of length $d$ and a return interval of length $d$. Keep blocks in which the fraction outside $G$ in $t$-measure is at most $\delta d/(8L_0+2d)$, with $\delta$ from (2). Almost every point of the image of $G$ in $F$-coordinates is a density point, so these deterministic disjoint blocks cover all but $o(|G|)$ of $G$ in physical measure. This follows by dominated convergence for the block containing each such point, since its length in $F$-coordinates tends to zero. There are at least $c|G|/\ell$ kept blocks for large $n$, and the different compact classes are separated. On each crossing interval the exceptional set after rescaling to unit length has measure at most $\delta$.

Use the draft's local Poisson event with the strengthened crossing lemma of §2 and its original bounded-path, return, buffer and outward guard requirements. The extra event only uses increments in the crossing interval. The bounded return has a uniform positive conditional probability over all allowed endpoints of that interval. The outward guards use only past or future increments away from the block. Thus the success probability stays bounded below uniformly. Truncate guards at $A\log n$ in $t$ and group the ordered kept blocks cyclically into $O(\log n)$ groups with disjoint enlarged blocks in each group. As in the draft, Chernoff and the exponential guard bound give a fixed positive fraction of successes with failure $o(n^{-1/2})$, allowing conditioning on total count $n$.

**Buffer and comparison details.** For a successful block fix a point $x_*\in G$ in it. If a bin covers a buffer, its width $w$ is at least $cL_0\ell$, and every point in the bin is within $Cw$ of $x_*$. Its length is below $h_0/2$ on the consistency event. By (5) on the bin the two true averages at the buffer midpoint differ in the required direction by at least $g_0 w/2-C\eta g_0w\ge g_0w/4$. The true CDF chord gap is therefore at least $g_0ab/4$ in magnitude for left and right lengths $a,b$. Since $ng_0\ell^2/\sqrt M=1$, the scaled gap dominates a fixed multiple of the product of the two $t$-distances. As in the draft the empirical chord error is at most $2B_0+B_1+C\min(A_1,A_2)$ for those distances $A_i$, by the outward guards and comparable interpolation weights. Choosing $L_0$ large forces a profitable cut of gain at least $cf_0/n$. Hence each buffer has a knot.

Between those two knots use the draft's competitor bridging the crossing and return intervals, with buffer pieces of length about $\rho$ in $t$. Equation (5) compares $f$ on the block to one affine function with uniform error at most $C\eta g_0 L_0\ell$. By testing each piece's bias against the affine piece average and adding the empirical noise, the total cost in units $nL/f_0$ is at most
$$
 C\{d^3+\gamma^2/d+L_0(\rho^2+\gamma^2/\rho^2)+\eta^2 L_0^3\}.
$$
Here $\gamma$ bounds the buffer process, including the bridge endpoints. Take $L_0$ large, $d$ sufficiently small, then $\rho,\gamma$ small, and finally $\eta$ small. These choices are absolute and precede selection of the compact classes. Thus the fit's energy between the two knots is $O(d^3)$, including an $o(1)$ tolerance term. At the left knot $|u|\le\gamma$, so $u(d\,\cdot)/\sqrt d$ satisfies the two smallness requirements by Cauchy–Schwarz. There are at least $c\sqrt M$ substantial crossing observations **in $G$**.

**The key split.** If two such observations share a bin of width $w$, choose the first as $x$ in (5). For *every* interior cut the difference of the right and left true averages differs from $f'(x)w/2$ by at most $2\eta g_0w$. Thus the CDF chord gap $D$ (chord minus true CDF) has the sign of $f'(x)$ and satisfies $|D|\ge g_0ab/4$ even if the density oscillates on every interval.

For completeness, the gain at a cut is $wz(2D-z)/(ab)$ with $z=A-P_n$. Each substantial observation has margins at least $\beta/n$ on both sides, and cannot be a knot. The common bin lies inside the comparison span. Its height $H_0$ is bounded by $6f_0$, since otherwise $nL_{\rm bin}/f_0\ge n w H_0^2/(4 f_0)$ contradicts the small local cost. Between the observations $z$ rises with slope $H_0$ and has jumps $-1/n$. For positive derivative take the last upward passage through zero, for negative derivative the first. Move to its right or left respectively to obtain $|z|=\kappa/n^2$ of the required sign. No jump intervenes for sufficiently small fixed $\kappa>0$, since it would force another passage on that side. The margins give $a,b\ge\beta/(12nf_0)$. Choose $\kappa$ small for this class so $|z|\le |D|$. The gain is at least $\kappa g_0w/(4n^2)\ge c(f_0,g_0)n^{-3}$. Take the tolerance smaller than the minimum of these positive constants times $n^{-3}$ across the finitely many classes. This excludes a shared bin.

The buffer knots separate different blocks. Each class contributes at least
$$
 c\, |G|\sqrt M/\ell=c\,n^{2/3}|G|(f_0 g_0)^{1/3}.
$$
Summing proves the lower bound. All density-dependent radii, tolerance constants and sample-size thresholds are chosen for finitely many classes *before* taking $n\to\infty$.

## 4. Where the conditions matter

**Compact densities of bounded variation.** The argument extends with $f'$ the ordinary a.e. derivative. In (1) use the variation measure on the interior of each interval, and a representative with values between the one-sided limits. Variations of disjoint interiors sum to at most the total. Under dyadic refinement the local variation divided by width tends a.e. to $|f'|$ by differentiation of measures (the singular part has zero derivative a.e.). The same uniform integrability proof applies. For the lower bound, a BV function is differentiable a.e., which suffices for (5). The regular comparator is still consistent, since on equal cells of width $h$ its bias squared is at most $h\,\mathrm{TV}(f)^2$ and the variance is at most $1/(nh)$.

Thus within compact BV the condition for expected order $n^{2/3}$ is exactly that the ordinary derivative be nonzero on a set of positive measure. At a differentiability point with $f=0$ in the interior, nonnegativity implies $f'=0$. When $I=0$, $\mathbb E m^+=o(n^{2/3})$. For example take $f$ proportional to one plus the Cantor function. This is continuous, positive, nonconstant and of bounded variation with derivative zero a.e. It is not absolutely continuous, so it is outside $H^1$. The argument gives no precise smaller exponent for this example. The [step-density note](step-counts.md) gives more information in that special case.

**Whole line.** The lower proof localizes on arbitrary finite collections of compact classes for $H^1(\mathbb R)$ densities. The regular comparator is still consistent on a whole-line grid, and all the bins used in the lower bound are forced inside the selected neighborhoods. Thus if $I=\infty$, take classes capturing any fixed amount first. This gives $m^-/n^{2/3}\to\infty$ in probability. If $I$ is finite and positive the same proof gives the stated lower bound. No compact upper conclusion follows on the line without tail control. See [the tail examples](heavy-tail-counts.md) and [the plateau counterexample](general-densities.md). A sufficient condition is a countable partition into bounded intervals with $\sum (|S|\max(\sup_S f,V_S))^{2/3}<\infty$, as in the latter note. Indeed putting $X=n|S|\max(\sup_S f,V_S)$, (1) gives $C X^{2/3}$ when $X\ge1$, and the expected observation count suffices when $X<1$.

The sharp universal mean constant, fixed numerical tolerances and KDE pilots are separate questions.

## 5. Almost sure order, and moments of the envelopes

*This section was part A of an older note. An AI agent refereed it ([report](../reviews/almost-sure-referee.md)). For $f\in H^1[0,1]$ the almost sure limit itself is **Lean** ([almost-sure-lean.md](almost-sure-lean.md)). The moments of the envelopes are still used in [limit-theorem.md](limit-theorem.md), [tail-criterion.md](tail-criterion.md) and [tail-order-criterion.md](tail-order-criterion.md).*

On a single iid sequence $cI\le\liminf_nn^{-2/3}m_n^-\le\limsup_nn^{-2/3}m_n^+\le CI$ almost surely, with absolute $c,C>0$. The failures of fixed bounds with a little slack have summable probabilities, so independence across $n$ is not needed.

### 5.1 The upper bound (A1)

Do the deterministic subdivision of §1 on a fixed interval $S$. Before conditioning on total count $n$, the upper bounds on terminal intervals $J$ are functions of the separate Poisson increments there. In particular they are independent, **even though the selected histogram is global**. The local functions bound all choices of the end knots, using the oscillation and tube variables in deterministic windows. The only property of an actual fit needed to apply them is the local one-chord comparison. It holds for all fits of excess loss at most $n^{-3}$ eventually, since in a terminal interval of mass parameter $\lambda_J=nP(J)>4$ the permitted tolerance $a_J/n=\lambda_J/(n^2|J|)$ exceeds $n^{-3}$.

For $\lambda_J>4$ call the envelope $Y_J$. The argument of §1 gives
$$
 \|Y_J\|_{12}\le C\sqrt{\lambda_J}.
$$
Indeed, in the window estimate replace the fourth moments by sixteenth moments, bounding the sum over selected cells by $(1+2B_U)^{15/16}(\sum K_J^{16})^{1/16}$. Hölder uses the 45th moment of the energy budget, which is available. The depth sum has factors $2^{-i/2+i/16}$ and the window maximum at span scale $j$ costs $2^{j/12}$ against $2^{-j/2}$. For $\lambda_J\le4$ just sum all observation counts in such cells, a single Poisson variable of mean at most $n$. Those small cells have total mean at most $2\sum\sqrt{\lambda_J}$.

Let $Y$ be the sum of all the envelopes. Its unconditioned expectation obeys the right side of (1) in §1. Also
$$
 \|Y-\mathbb E_{\rm Pois}Y\|_{12}\le C\sqrt n.
$$
For the large cells, expand the centered twelfth power. Independence deletes singleton indices and each multiplicity $k\ge2$ costs at most $C\lambda_J^{k/2}$. Summing gives at most $C(\sum\lambda_J)^6$. The small-cell Poisson sum has centered twelfth moment at most $C(n+n^6)$. Thus for fixed $\eta>0$, after conditioning,
$$
 \Pr\{Y>\mathbb E_{\rm Pois}Y+\eta n^{2/3}\}
 \le C_\eta\sqrt n\,n^{6}/n^8=C_\eta n^{-3/2}.
$$
Here the threshold uses the original Poisson expectation. No comparison between two centerings is needed. Higher fixed even powers make the polynomial decay arbitrarily fast.

Borel–Cantelli, followed by a countable sequence of $\eta\downarrow0$, gives the almost sure version of (1) after division by $n^{2/3}$ and passage to the limsup. Refine each fixed finite partition as in §1. For every fixed finite union $D$ of intervals we obtain on a probability-one event
$$
 \limsup_n n^{-2/3}\sup_H m_D(H)\le C\int_D(f|f'|)^{1/3}, \tag{A}
$$
where $m_D$ counts first observations in $D$ and the supremum uses excess loss at most $n^{-3}$. For countably many prescribed unions intersect the events. The supremum for limiting counts follows by stabilization.

### 5.2 The lower bound (A2)

In §3 only the following estimates need upgrading.

1. A regular comparator has $L=O(n^{-2/3})$ almost surely. Use $\lceil T\rceil$ equal bins for $T=n^{1/3}$. The bias bound is deterministic by Poincaré. In the Poisson model each centered noise contribution to $nL$ is $(N_J-nP(J))^2/(n|J|)$ with uniformly bounded moments of every fixed order since $f$ is bounded and $n|J|\asymp T^2$. The independent centered twelfth moment of their sum is $O(T^6)$, its mean before centering is $O(T)$, and failure above a sufficiently large multiple of $T$ costs $O(\sqrt n\,T^{-6})=O(n^{-3/2})$ after conditioning. This excludes large bins near the chosen differentiability classes eventually.
2. Each crossing block needs just a fixed success probability. No summable rate in the exceptional-set lemma is needed. With guards truncated at $A\log n$, the probability of too few good blocks after conditioning is bounded by
$$
 C_f\sqrt n\left[(1+\log n)e^{-c_fT/(1+\log n)}+Tn^{-cA}\right].
$$
Take $A$ large enough to make this summable. The good-block fraction and hence the count lower bound hold eventually a.s. for all the finitely many classes. The constants in the local tests were fixed before taking $n$ large.

These two steps prove the claim, including the lower bound for all fits within $c_f n^{-3}$. For the uniform density the lower bound is zero and (A) still implies $m_n^+/n^{2/3}\to0$ a.s.
