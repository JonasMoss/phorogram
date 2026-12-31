# How much must a histogram learn about its own sample?

See [the information threshold theorem](information-theorem.md) for the main statement, proof dependencies and open questions.

See [Lean verification and remaining steps](haar-risk-lean.md) for the geometry lower bound and the adaptive Gaussian comparison. See [fixed Haar](wavelet-oracle.md), [translated trees](translated-haar.md) and [issue 8](https://github.com/JonasMoss/phorogram/issues/8). All results are pointwise for iid data X from a fixed density $f\in H^1[0,1]$. Put $m=n^{1/3}$, $A=f'^2$, $J=\int (Af^2)^{1/3}$, $K=3/(2\sqrt[3]6)$, $Z\sim N(0,1)$. Information is measured in nats. Multiply bits by $\log 2$. All selections are measurable.

## Three results

1. For **any finite interval partition** P, if $I(X;P)=o(m)$, the empirical histogram has $\liminf m^2 E L\ge KJ$. No minimum width, balance, grid or tree assumption.
2. For a binary interval tree T with both child fractions at least a fixed $\eta>0$, if $I(X;T)=o(m)$, even unrestricted empirical keep-or-kill with full knowledge of X and f has $\liminf m^2 E L\ge K E|Z|^{4/3}J$. This includes arbitrary pruning. Only the geometry of the available splits is charged. Finite trees can be extended deterministically by bisection.
3. Conversely, for each nonconstant f, a balanced design using one binary choice of split location per block plus pruning beats both bounds with $O(m)$ bits. A rule using an accurate pilot and a fixed block budget works pointwise across a class described below. We also obtain the upper bound for all fixed $H^1$ densities if the budget can grow slowly.

For a strict fixed improvement in limsup, the corresponding information must be $\Omega(m)$ by subsequences. This concerns dependence on the *same* observations whose bin counts are used. Information in a separate independent training sample is free. A continuous statistic can have infinite mutual information even when just one real parameter is reported. The bounds are sufficient conditions for an obstruction, not characterizations of all failures.

## Information inequality

Suppose a score $S(X,y)$ changes by at most $c n^{-2/3}$ when one observation changes, uniformly over deterministic y. The bounded differences exponential moment bound gives
$\log E\exp\{\lambda(E S(X,y)-S(X,y))\}\le \lambda^2 c^2/(8m)$.
Apply the relative entropy variational inequality to the joint law of $(X,Y)$ against the product of its marginals, then optimize $\lambda>0$. Thus

$$
E S(X,Y)\ge \inf_y E_X S(X,y)-c\sqrt{I(X;Y)/(2m)}.
$$

In the infimum y is fixed. This also works conditional on independent public randomness with conditional mutual information, by averaging and Jensen.

### Arbitrary partitions

Write $f_I$ for the cell average and $H_I=P_n(I)/|I|$. For fixed M use

$$
S(X,P)=\sum_I |I| \min\{m^2[\operatorname{Var}_{U(I)} f+(H_I-f_I)^2],M\}.
$$

Here $U(I)$ denotes the uniform law on I. This is at most scaled integrated loss. The clipped function of $m(H_I-f_I)$ is $2\sqrt M$-Lipschitz. Multiplication by cell length cancels the reciprocal length in the changed count. Two affected cells give $c=4\sqrt M$.

It remains to show $\lim_{M\to\infty}\liminf_n\inf_P E S\ge KJ$. Use a diagonal sequence approaching this iterated limit with $M\to\infty$, and integrate the expected clipped integrand over x. Fix a differentiability point with $f(x)>0$ and $A(x)>0$, consider its cell width h, and pass to subsequences realizing the pointwise liminf and a limit of $mh$.

* If $mh\to t\in(0,\infty)$, differentiability gives $m^2\operatorname{Var}_{U(I)} f\to At^2/12$ even for off-center x. A binomial CLT gives $m(H_I-f_I)\Rightarrow N(0,f(x)/t)$. Truncate at any fixed level before sending it to infinity. The lower limit is at least $At^2/12+f(x)/t\ge K(Af^2)^{1/3}$.
* If $mh\to\infty$, the approximation term diverges. For shrinking h use the same variance expansion. Otherwise pass to limiting endpoints and use positive variance on every nondegenerate limiting interval containing x, by the nonzero derivative.
* If $mh\to0$ and $nh\to\infty$, the binomial CLT gives a centered normal after scaling by $\sqrt{nh}$, so the absolute m-scaled error diverges in probability. If $nh$ stays bounded along a subsequence, an empty cell has probability bounded below and then $m f_I\to\infty$. These cases exhaust further subsequences.

Other points need only nonnegativity. Fatou proves the bound. In particular an oracle choosing among $\exp(o(m))$ arbitrary prescribed partitions cannot improve the deterministic first-order optimum.

### Trees and global shifts

Apply the information inequality to the clipped critical-band score in [the tree proof](translated-haar.md). Its uniform deterministic expectation lower bound and bounded differences apply unchanged. Send the cutoffs to their limits only after n. The same proof needs small information only for the nodes in each fixed band, a potentially weaker condition.

More generally if Y is any description of a family of trees, take the infimum of band scores within that family. Bounded differences persist. If the deterministic expectation bound holds uniformly over these families, the same conclusion follows. For example, a family may contain all global dyadic shifts by the net argument in the tree proof. This accounts for the continuous shift without pretending its exact mutual information is finite.

## An adaptive construction with two possible locations

Set $T=53/20$, $p=2/5$, $q=p(1-p)=6/25$. Within each prescribed block allow either no cut, a cut at p or a cut at $1-p$. The two locations require one geometry bit. The prune decision is separate. The final partition uses at most $\log_2 3$ bits per block under a joint code. Equivalently maximize the split gain over the two locations, then retain it only if positive. This is a single local refinement, not an analysis of indefinite longest-first recursion.

For a block of width $h\sim t/m$ near x the limiting expected **n times** true loss of the best option is

$$
D(t,x)=f+At^3/12-H+E\min\{H,fZ_1^2,fZ_2^2\},\qquad H=At^3q/4,
$$

where the standard normals have correlation $p/(1-p)=2/3$. Indeed the root squared noise has mean tending to f, the two possible splits save the same squared bias H, and each introduces the squared error of its Haar coefficient. The multinomial CLT gives the joint Gaussian contrast errors. Their covariance follows by taking the inner product of the two normalized centered prefix indicators. No independence between blocks is required.

For a positive bounded dyadic step function t bounded away from zero, divide each step interval into equally spaced blocks with count rounded from $m|I|/t_I$, at least one. Then the scaled expected oracle loss converges to $\int D(t,x)/t\,dx$. Here are details for $H^1$. At each differentiability point the two squared bias savings times n converge to H. The gain is the maximum of zero and the two savings minus squared noise, hence bounded by the unsplit bias times n. The root noise expectation is exactly $P(I)(1-P(I))/|I|$ for each block I. For domination after division by $mh$, the block bias contributes at most a constant times the block average of $f'^2$ by Poincaré. These averages converge in $L^1$ by continuous approximation and mesh convergence, hence are uniformly integrable. This proves the integral limit.

At $t_*=T(f/A)^{1/3}$ the integrand becomes $(Af^2)^{1/3}C_2$ with

$$
C_2=\frac{1+T^3/12-H_0+E\min(H_0,Z_1^2,Z_2^2)}{T},
\qquad H_0=T^3q/4.
$$

Numerically $C_2\approx0.67562$. The [rational certificate](../sim/haar_adaptive/certificate.py) proves $C_2<0.678<0.682<K E|Z|^{4/3}$. To see why it works, rotate to independent standard normals U,V so $Z_{1,2}=(\sqrt5 U\pm V)/\sqrt6$. Fold the angle into $[0,\pi/2]$. The minimum square is radius squared times $v=(\sqrt5\cos\theta-\sin\theta)^2/6$. Integrating the exponential radius squared gives $2v(1-e^{-H_0/(2v)})$, increasing in v, zero at zero. Substitute $r=\tan(\theta/2)$, with probability weight $4/[\pi(1+r^2)]$. The expression inside the square decreases, so either endpoint bounds its absolute maximum. The script rounds $H_0/(2vm)$ upward to bound the exponential from below (using zero if the rounded value reaches one), uses $(1-x)^k\le e^{-kx}$ and classical bounds $3.14159<\pi<22/7$. The lower bound uses Jensen for the $7/6$ moment of a Gamma(20,1) variable and the gamma recurrence.

The [verified statistical construction](haar-risk-lean.md) chooses a deterministic
integer subdivision count per macroblock and proves strict oracle separation.
The pilot and enumeration arguments below use a different implementation.

## Budget and data-driven selection

For fixed integer B at least 1 enumerate rational dyadic step schedules with $t\ge1/B$. Use the first $\lfloor\log(n+2)\rfloor$ schedules with at most m step cells, including t=1. For each, fit the allowed histogram closest in squared distance to the same pilot, then choose the best fit over schedules. The number of blocks is at most $(B+1)m$. Joining the dyadic step cells and recursively halving the list of blocks within each cell realizes every candidate in a tree with child fractions at least 1/3. The step cells can always be refined in the enumeration to one common dyadic level per schedule. Thus both geometry and final partition have entropy $O_B(m)$. No smoothness of the data-dependent partition is presumed.

If $E\|g-f\|_2^2=o(m^{-2})$, triangle inequality gives root mean squared loss at most the true menu oracle's root mean squared loss plus twice the pilot root mean squared error. Take any fixed schedule, then the infimum, to get

$$
\limsup m^2 E L\le C_2 J+\frac{\int A}{12 B^2}.
$$

Indeed cap $t_*$ below by $1/B$ and above by $R>1$. The integrand is
$f/t+(1/12-q/4)At^2+E\min(At^2 q/4,fZ_1^2/t,fZ_2^2/t)$.
Raising t increases it by at most the increase of $At^2/12$. Lowering t to R costs at most $2f/R$ above the original value. Where $A=0$ take R and where $f=0$ take $1/B$ (the derivative vanishes almost everywhere on the zero set). Approximate this bounded schedule by rational dyadic step functions using dominated convergence and then let R grow. A fixed B with $\int A/(12B^2)<0.004J$ suffices for strict separation. Thus a single preassigned B works across any class with a known bound on $\int A/J$ and $J>0$. If $B=B_n\to\infty$ the bound becomes $C_2J$ for every fixed density. For this, fix one enumeration of all positive rational dyadic step schedules, the same for all $B$. At stage $n$ use those among the first $\lfloor\log(n+2)\rfloor$ with $t\ge1/B_n$ and at most $n^{1/3}$ step cells. Every schedule then enters eventually. This holds with code bound $O(Bm)$, not necessarily $O(m)$.

The general estimator's guarantee uses the stated pilot condition. The true-target menu comparison needs no pilot assumption. For the linear density $f(x)=\frac12+x$ a fixed companded design using quantiles of the normalized intensity $1/t_*$ has bounded positive continuous local widths and achieves $C_2J$ directly by the same limit. The experiment uses that design, not the general schedule search.

## Reproduction

Run python certificate.py and python paired.py in [the simulation directory](../sim/haar_adaptive/). The latter uses exact multinomial counts under $f=1/2+x$, seed 27145 and the same counts for all fits. The slope pilot is $1+\hat s(x-1/2)$ with $\hat s$ the clipped estimate $8(1/2-F_n(1/2))$. It has squared error of order $1/n$ here. Global chooses between two common split fractions with separate pruning by block. This is a shared fraction experiment, not a sweep over translations. Local chooses separately. The one-level comparison does not estimate the optimum over all fixed trees. Finite-n values can fall below asymptotic lower bounds.
