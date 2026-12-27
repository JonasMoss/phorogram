# Knot noise, width cost and Gaussian selection

In the [homogeneous experiment](homogeneous-gap.md), use
$N=\sum (\Delta W)^2/l$ and $m$ fitted bins. Independent refitting at
the selected cuts costs exactly $m$ in conditional mean noise. The
quantity $E(N-m)$ measures the difference using the training noise.

For [a fixed tree of possible splits](#selection-from-a-fixed-tree)
a Gaussian identity expresses expected loss as the cost of independently
refitting a random common refinement plus a nonnegative term.
A [sharp cubic bound](#how-much-width-cost-must-remain) keeps part of
the width cost at the actual cuts. It extends to
[choosing a tree on the same data](#choosing-a-tree-on-the-same-data).
Even exponentially many preassigned trees
[miss the unrestricted optimum in fitting score](#why-preassigned-trees-miss-the-free-optimum).
The unrestricted risk comparison remains open.

## One movable knot, including the option to reject it

On a deterministic parent of length $T$ with $2d<T$, permit one split
at any $u\in[d,T-d]$. Set
$$
 r=d/(T-d),\qquad V=(1-\tfrac12\log r)^{-1},\qquad
 b=T^{3/2}/4,\qquad \beta=b-\sqrt{Td(T-d)}/2,
$$
$$
 J=\left(\sqrt{V+4(1-r)/\pi}-\beta\right)_+^2-1.
$$
For a mandatory split the best-fitting cut satisfies $E(N-2)\ge J$.
For an optional split at price $\lambda$, if
$b-\beta>\sqrt\lambda$ and $b-\sqrt\lambda\ge1$, then
$$
 E(N-m)\ge J-p\{G(b-\sqrt\lambda)-G(b+\sqrt\lambda)\},
$$
$$
 p=\min\left(1,\frac{2\lambda}{\pi(1-r)}\right),\qquad
 G(x)=x\exp(-x^2/2)/\sqrt{2\pi}.
$$

For $T=4,d=1.58,\lambda=0.24$ this gives **0.16785** extra noise
per parent for a mandatory split and **0.10276** for the penalised fit.
Here $T<3d$, so the optional rule covers every feasible partition of
this deterministic interval. The latter lower bound is over 0.025 per
unit length. It also exceeds 0.026 per parent uniformly at $T=4$,
$d\in[1.54,1.62]$, $0\le\lambda\le0.25$. Indeed, bound $V$ below
and $\beta$ above at the lower endpoint, use the upper endpoint for
the other occurrences of $r$, and take the largest price in the
correction since $G$ decreases above one. At the regular-optimal
parent length $T=2\sqrt[3]6$, $d=1.58$, $\lambda=0.24$ the extra
noise still exceeds 0.044 per parent. Also $B+m\ge T r_*$ for every partition by the
regular-bin inequality applied binwise. Consequently this gives a strict
gap for repeated length-four blocks with forced block boundaries.
The proof does not condition on endpoints selected from the data.

**Proof.** The fitted noise on a split parent equals the squared
normalised total increment plus $Z_u^2$, where $Z_u$ is the standardised
right-minus-left Brownian contrast. The selector maximises $|Z_u+\mu_u|$
with $\mu_u=\sqrt{Tu(T-u)}/2\in[b-\beta,b]$. Write $M=\max_u Z_u$.
The chosen noise magnitude is at least $(|M|-\beta)_+$.
Indeed for $M<0$ every noise contrast is at most $M$. For $M\ge0$
compare with a knot attaining $M$ and apply the triangle inequality.
The normalised total increment contributes one in expectation. The
reverse triangle inequality in $L^2$ therefore reduces the first claim
to $E M^2\ge V+4(1-r)/\pi$.

In log odds coordinates $t=\log(u/(T-u))-\log r$ the contrasts have
Ornstein–Uhlenbeck covariance $e^{-|t-s|/2}$ on $[0,H]$, $H=-2\log r$,
by the bridge covariance. Define
$$
 C=V\left((Z_0+Z_H)/2+\tfrac14\int_0^H Z_t\,dt\right)
$$
in these coordinates. Direct integration yields
$\operatorname{Cov}(C,Z_t)=V$ for every $t$, hence
$\operatorname{Var}C=V$ and the process $Z-C$ is independent of $C$.
Thus $\operatorname{Var}M\ge V$. Furthermore the increment variance
$2(1-e^{-x/2})$ dominates $2(1-r)x/H$ on $[0,H]$ by concavity.
Sudakov–Fernique comparison with $\sqrt{2(1-r)/H}\,W(t)$ and reflection
give $EM\ge2\sqrt{(1-r)/\pi}$. This proves the desired second moment.
The comparison can be applied on nested finite grids followed by
monotone convergence of the maxima minus their initial value.

If no split is chosen, all observed contrasts have absolute value at
most $\sqrt\lambda$. Then $M<0$ and $|M|\le|Z_{T/2}|$ in the original
coordinates. The previously credited lower bound $(|M|-\beta)_+^2-1$
can therefore be removed at cost at most
$(Z_{T/2}^2-1)1_{\{|Z_{T/2}+b|\le\sqrt\lambda\}}$ in expectation,
since the displayed variable is nonnegative even on samples where
some other knot earns a split. Moreover both endpoint cuts
must also fail to earn a split. Given the midpoint contrast, their
noise contrasts are conditionally independent normals with variance
$1-r$ by the OU covariance. Each must land in an interval of length
$2\sqrt\lambda$. Bounding both probabilities by length times peak
density shows that their joint conditional probability is at most
$p$. Multiplying the midpoint bound by $p$ and integrating against
a standard normal density gives the stated correction. The parent increment is common
to both choices.

## Why a general equal-rank Stein argument can fail

A two-partition example shows that even fixed counts and a straight
line do not ensure $E(N-m)\ge0$ for every menu. Let $s$ grow and fit
on $[0,20s]$. Give the optimiser just two partitions, each with three
bins, specified by their internal cuts in units of $s$:
$$
 P_s=(4+\epsilon_s,9),\qquad Q=(8,10),\qquad
 \epsilon_s=\frac{8\sqrt{80}}9 s^{-3/2}.
$$
Both respect any fixed floor eventually and all prices cancel.
In the white-noise coordinates rescaled to $[0,20]$ write $D_s=P_s-Q$
for the projection difference, $D$ for its limit, $f(x)=x$ and
$Z$ for white noise. The signal in these coordinates is $s^{3/2}f$.
Direct projection gives
$$
 \langle f,Df\rangle=0,\quad \|Df\|^2=80,\quad
 \langle Df,D^2 f\rangle=435/22 .
$$
For example $Df$ has successive values $-2,5/2,-5/2,11/2,-1/2$
on the common refinement with cuts $4,8,9,10$.
Differentiating minus the sum of cubic biases yields
$\langle f,D_sf\rangle=(9/4)\epsilon_s+O(\epsilon_s^2)$.
After division by $2s^{3/2}\sqrt{80}$, the score difference converges
to $1+\langle n,Z\rangle$, $n=Df/\sqrt{80}$.
This follows in probability since the moving interval projections
converge in Hilbert–Schmidt norm. The quadratic noise forms converge
in $L^2$ as well, by the Gaussian quadratic moment identity and zero
trace. Ties in the limit have probability zero. Subtracting the
baseline noise of $Q$ and conditioning on the scalar normal gives
$$
 \lim E(N-3)=E[\langle Z,DZ\rangle 1_{\{\langle n,Z\rangle>-1\}}]
 =-\frac{87}{352}\frac{e^{-1/2}}{\sqrt{2\pi}}
 =-0.05980\ldots .
$$
Indeed the conditional mean given $\langle n,Z\rangle=x$ is
$\langle n,Dn\rangle(x^2-1)$. This is a restricted-menu obstruction.
The [comparison for many freely moving cuts](knot-tilt.md#many-movable-knots-near-the-largest-count)
uses the full set of feasible locations near the largest count.
For the unrestricted penalised optimum, [positive excess is proved
on part of the parameter range](knot-tilt.md#positive-excess-at-the-penalised-count).

## Selection from a fixed tree

**Theorem (Lean in finite Gaussian coordinates).** In Gaussian white noise of unit intensity on
$[0,L]$, fix a deterministic finite binary tree of interval splits.
Each internal node has a specified cut strictly inside its interval.
A pruning may stop at any node or use its cut and continue on both
children. Take any nonempty deterministic menu of prunings, with any
finite deterministic penalty $p(S)$ for each pruning $S$. Select the
largest fitted squared energy minus penalty and fit the empirical
heights. For any deterministic square-integrable signal $f$ the
expected integrated squared loss is at least
$$
 \min_{S\in\mathcal J}\{ B_f(S)+m(S)\},\qquad
 B_f(S)=\|f-P_S f\|^2 ,
 \tag{1}
$$
where $P_S$ is bin averaging, $m(S)$ counts bins, and $\mathcal J$
consists of common refinements of nonempty subfamilies of the menu.
In particular, if the menu is closed under common refinement, the
lower bound is the risk of the **best fixed member of the menu**.
This includes all prunings subject to a minimum width.

[`SplitTree.tree_oracle`](../lean/HaarRisk/KnotPruning.lean) proves (1)
for arbitrary signal coefficients, with the noise of the global constant
integrated separately. [`Menu.closed_oracle`](../lean/HaarRisk/KnotIdentity.lean)
and [`Menu.floor_oracle`](../lean/HaarRisk/KnotPruning.lean) give the
two special cases. All declarations here are in `OracleCount.Knot`.
The [axiom checks](../lean/KnotCheck.lean) cover the four fixed-tree
results, including the sharpness example.

**Paper.** The passage from an arbitrary $L^2$ signal and continuous
white noise to these finitely many independent Gaussian coordinates
uses the orthonormal basis below. Lean starts with this joint law,
the signal energy and its coefficients. It verifies the
[bin energy and count formulas](../lean/HaarRisk/KnotTree.lean)
by the inverse Haar transform.

For $f(x)=x$, every term in (1) is at least $r_* L$ by the
[width identity](knot-tilt.md#what-to-measure), even for a menu at a
prescribed count. The [quantitative version below](#how-much-width-cost-must-remain)
shows how much of the width cost survives selection. An independent
AI agent contributed to the proof and checked the argument. No human
has read this.

### A random common refinement

Identify $S$ with its set of used splits. These sets contain the
ancestors of all their members, so union gives common refinement.
Each bin of the refinement is a bin of some contributing pruning,
since tree intervals containing a given point are nested. This
explains why a minimum width is preserved. Write $\mathcal P(S)$
for the bins.
Use the orthonormal system consisting of the global constant of norm
one and the unit Haar contrast at each possible split. The contrast is
constant on each child, vanishes outside its parent and has mean zero.
The global constant and the contrasts in $S$ form a basis for the
histogram space of $S$. In particular $m(S)=1+|S|$.

Write $\mu_i$ for the signal coefficient at split $i$, $h_i=\mu_i^2$,
$Z_i$ for the independent standard normal noise coefficients and
$V_i=(\mu_i+Z_i)^2$. The selector $\widehat S$ maximises
$$
 F_S=\sum_{i\in S}V_i-p(S).
$$
There are almost surely no ties between distinct sets. Let $d_i$
be the deficit of the best member containing $i$ relative to the
maximum, or $\infty$ if none contains it. Draw one independent
mean-one exponential $E_0$ and let
$$
 S^+=\{i:d_i\le 2E_0\}.
$$
This is the union of all members within $2E_0$ of the best score.
Writing $\mathcal L=B_f(\widehat S)+N(\widehat S)$ for the realised loss,
we have the exact identity
$$
 E\mathcal L= E[B_f(S^+)+m(S^+)]
       +\sum_i h_i E[(d_i/2)e^{-d_i/2}] ,
 \tag{2}
$$
with zero summand at infinite deficit. The same exponential for all
coordinates makes the first term an average over $\mathcal J$.

**Lean.** [`Menu.refinement_identity`](../lean/HaarRisk/KnotIdentity.lean)
proves (2). The coordinate set contains only splits used by some menu
member. The proof uses one uniform draw
$u=e^{-E_0}$ for the whole [refinement](../lean/HaarRisk/KnotJoin.lean).
The Lean variable `deficit` is $d_i/2$. With the other coordinates
fixed, inclusion occurs above a threshold $t$ for $V_i$, with ties
on a [null set](../lean/HaarRisk/KnotThreshold.lean).
[`scalar_identity`](../lean/HaarRisk/KnotScalar.lean) integrates the
threshold indicator directly. On the omission interval put
$q=(t-(\mu+z)^2)/2$. The derivative of
$[(z+\mu q)e^{-q}-z]\varphi(z)$ is
$[(1-\mu^2+\mu^2q)e^{-q}-(1-z^2)]\varphi(z)$, and the primitive
vanishes at both ends. Outside the interval $q$ is set to zero.
Integrating and using $E(1-Z^2)=0$ gives the split identity below.

**Paper, general test functions.** For a single $V=(\mu+Z)^2$, $h=\mu^2$, and any bounded
measurable $\psi$, use
$$
 E[(Z^2-h)\psi(V)]
  =E[(1-2h+h E_0)\psi(V+2E_0)] .
$$
For $\psi(v)=e^{-tv}$, $t\ge0$, both sides divided by $E e^{-tV}$
are $(1-2h)/(1+2t)+h/(1+2t)^2$, by completing the Gaussian square.
Uniqueness of Laplace transforms for finite signed measures gives
the identity. Condition on all the other coordinates and use the
indicator of inclusion of $i$ as $\psi$. Raising $V_i$ by $2E_0$
forces inclusion precisely when $2E_0\ge d_i$, up to null ties.
Integration over the exponential gives
$$
 E[(Z_i^2-h_i)1_{\{i\in\widehat S\}}]
  =(1-h_i)P(i\in S^+)+h_i E[(d_i/2)e^{-d_i/2}].
$$
Sum and add the risk of the one-bin fit, since using split $i$
replaces squared signal error $h_i$ by squared noise $Z_i^2$.
This proves (2) and hence (1).

## How much width cost must remain?

**Theorem (Lean in finite Gaussian coordinates).** Under the fixed-tree hypotheses above, take
$f(x)=x$, $d_*=\sqrt[3]6$ and $r_*=3/(2d_*)$. Put
$$
 G(S)=B(S)+m(S)-r_*L=\sum_{I\in\mathcal P(S)}
       (l_I-d_*)^2(l_I+2d_*)/12,\qquad w= E G(\widehat S)/L ,
$$
where the sum runs over the bins of the pruning. Then
$$
 \frac{E\mathcal L}L-r_*\ \ge\ \frac{w\min(w,1)^2}{4096}.
 \tag{3}
$$
The cubic power for small $w$ is sharp over these menus, including
menus with a fixed count and a common penalty. An independent AI
agent contributed to the proof and checked the argument. No human
has read this.

[`SplitTree.tree_cubic`](../lean/HaarRisk/KnotPruning.lean) proves (3)
with [`SplitTree.widthCost_eq`](../lean/HaarRisk/KnotTree.lean)
identifying the sum over bin lengths.
[`Menu.retained`](../lean/HaarRisk/KnotCost.lean) proves (4) for
arbitrary signal coefficients, writing $b$ as `target` and $\sqrt a$
as `b`. For a sufficiently wide omission interval,
[`scalar_cubic`](../lean/HaarRisk/KnotCubic.lean) subtracts a derivative
whose primitive vanishes at both ends of the interval.
The hyperbolic-function calculation below is an alternative paper proof.

The distinction from (2) is that $G$ is evaluated at the **actual**
cuts. In particular, negative expected excess noise can cancel only
part of a positive expected width cost.

### Keeping a fraction of the width cost

For any signal $f$, take any deterministic lower bound $b$ on
$B_f(S)+m(S)$ over $\mathcal J$, and write $G_f=B_f+m-b$. For
$0<a\le1/256$ we claim
$$
 E\mathcal L-b\ \ge\
 a E G_f(\widehat S)-8a^{3/2} E[m(\widehat S)-1].
 \tag{4}
$$
In (2) keep the fraction $a$ of $G_f(S^+)$ and discard the rest,
which is nonnegative. Adding split $i$ changes $B_f+m$ by $1-h_i$.
With $r_i=d_i/2$, the remainder after subtracting $a E G_f(\widehat S)$
is therefore bounded below by
$$
 \sum_i E\left[1_{\{i\notin\widehat S\}}e^{-r_i}
                  (h_i r_i-a(h_i-1))\right] .
 \tag{5}
$$
It suffices to bound each term below by $-8a^{3/2}P(i\in\widehat S)$.

Fix the other coordinates. Only $h=h_i>1$ needs attention, and
we may orient the contrast so $\mu=\sqrt h$. Write $y=|\mu+Z_i|$.
The best score including the split is $y^2$ plus a constant, and
the best excluding it is constant. Thus omission occurs for $y<s$
with $r_i=(s^2-y^2)/2$ there. Always or never using the split gives
zero contribution, so take $0<s<\infty$.

On $[0,s]$ the density of $y$ times $e^{-r_i}$ is proportional to
$\cosh(\mu y)$. Under this weight the average of $h r_i$ is
$x\coth x-1$ for $x=\mu s$, by integrating $y^2\cosh(\mu y)$ twice
by parts. For $x>0$,
$$
 x\coth x-1\ge x^2/(3+x).
$$
Indeed after clearing positive factors the difference has numerator
$(2x-3)e^{2x}+2x^2+4x+3$, with zero coefficients through degree
three and positive coefficients thereafter. When $s\ge\sqrt a\,\mu$,
the last lower bound is at least
$$
 \frac{a h^2}{3+\sqrt a\,h}\ge a(h-1)
$$
since $h^2-(3+h/4)(h-1)=(3h^2-11h+12)/4>0$. Thus the conditional
contribution to (5) is nonnegative.

Otherwise $s<\sqrt a\,\mu$, so any loss is at most
$$
 a h P(y<s)\le 2a^{3/2}\mu^3\varphi(3\mu/4)<4a^{3/2},
$$
where $\varphi$ is the standard normal density and the maximum of
$\mu^3\varphi(3\mu/4)$ occurs at $\mu=4/\sqrt3$. Since $s<\mu$,
the conditional inclusion probability is at least $1/2$. This proves
the required bound and (4) by summation.

For the straight line take $b=r_* L$. Since $m\le G+r_* L$ and
$8\sqrt a\le1/2$, (4) yields
$$
 E\mathcal L-r_* L\ge (a/2)E G(\widehat S)-8a^{3/2}r_* L .
 \tag{6}
$$
Take $\sqrt a=\min(w,1)/32$ and use $r_*<1$ to obtain (3).
For $w=0$ use (1).

### Sharpness and negative excess noise at a fixed count

**Lean.** [`midpoint_sharpness`](../lean/HaarRisk/KnotSandwich.lean)
gives both bounds on the loss per length and
$-2<E(N-m)\le -2+C/n^2$ for every maximizing rule.
[`midpointMenu_negative`](../lean/HaarRisk/KnotExample.lean) gives
eventual negativity. The [tree construction](../lean/HaarRisk/KnotBlocks.lean)
verifies the widths, scores and counts.
[`Blocks.mean_loss`](../lean/HaarRisk/Knot.lean) and
[`Blocks.mean_noise`](../lean/HaarRisk/Knot.lean) integrate the root
and forced boundary contrasts. For the upper bound,
[`sharp_upper`](../lean/HaarRisk/KnotSharp.lean) pairs the two signs
in the Gaussian density directly. The conditional sign argument below
is a paper proof.

Use $n\ge2$ consecutive blocks of length $2d_*$, forcing their
boundaries. Allow the midpoint split of each block, requiring
**exactly** $n-1$ splits among the $n$ blocks. Every candidate is a
pruning of one tree and has $2n-1$ bins. Use the same penalty throughout.
The complete midpoint grid has deterministic risk $r_*L$.
Each midpoint contrast has $h=(2d_*)^3/16=3$, so omitting a split adds
$2$ to the width cost. All menu members have $G=2$ and $w=1/(nd_*)$.

Write $U=\min_{1\le i\le n}|\sqrt3+Z_i|$ for independent standard
normals and $I$ for the minimiser. The fit omits just $I$. Compared
with the complete grid its loss changes by $3-Z_I^2$. Conditional on
the magnitudes, the mean sign of the winning observation is
$\tanh(\sqrt3 U)$ by the two normal densities. Consequently
$$
 0< E\mathcal L-r_*L
 = E[2\sqrt3\, U\tanh(\sqrt3 U)-U^2]\le 5 E U^2=O(n^{-2}).
$$
Positivity follows from (3). For the last estimate the density of
$|\sqrt3+Z|$ is bounded below on $[0,1]$ by a constant $c>0$,
so $P(U>u)\le e^{-cnu}$ there. For $u>1$ retain the tail of one
observation and bound the other $n-1$ tails by their values at one.
After division by $L=2nd_*$ the gap is of order $w^3$ by (3).

Thus $E(N-m)=-2+O(n^{-2})$. This also shows why (1) needs common
refinements for arbitrary menus. Every fixed member costs $r_*L+2$,
while the full grid is available in $\mathcal J$. Independent copies
on consecutive deterministic groups repeat the same per-length
comparison on arbitrarily long horizons at any sufficiently large fixed $n$.

## Choosing a tree on the same data

**Theorem (Paper).** In the unit-slope experiment let the horizon
$L$ tend to infinity. Specify a deterministic collection of
$\exp(o(L))$ finite trees, each with its own deterministic menu and
penalties as in (1). There is no bound on the size of an individual
tree and no minimum width is required. Choose a tree and a pruning
$\widehat S$ from its menu, both measurably from the data. Assume the
score deficit **within the chosen menu** is $o_P(L)$. Write
$W_L=G(\widehat S)/L$ and $w_L=E W_L$. With empirical heights,
$$
 \begin{aligned}
 \mathcal L/L &\ge r_*+W_L\min(W_L,1)^2/4096-o_P(1),\\
 E\mathcal L/L &\ge r_*+w_L\min(w_L,1)^2/4096-o(1).
 \end{aligned}
 \tag{7}
$$
The trees may have incompatible cuts and may share all the data.
An independent AI agent checked the argument. No human has read this.

The proof uses two maximised scores. This lets us concentrate the
values without having to bound the sensitivity of the selected cuts.

### Tilting the score

Fix $0<a\le1/256$, $\beta=a/2$ and $q=a^{3/2}$. Within a deterministic
menu use the centred scores
$$
 F_S=N(S)-B(S)-2X(S)-p(S),\quad
 X(S)=\sum_{I\in\mathcal P(S)}\int_I(x-\mathrm{mid}_I)\,dW,\qquad
 H(u)=\max_S\{F_S-u D_S\},\quad D_S=B(S)+N(S)-\beta G(S).
$$
This $F_S$ differs from the Haar score above only by a common random
term. For $0\le u\le q$, divide the tilted score by $1-u$. The
random part becomes $N-2X/(1-u)$, so the maximiser is exactly a
fit to the signal $f_u(x)=x/(1-u)$ with a changed deterministic
penalty. The new bias $B_u=B/(1-u)^2$ still satisfies
$B_u+m\ge r_*L$ on every pruning. Apply (4) with this signal and
$b=r_*L$, then subtract $B_u-B\le4uB$ to return to the original loss.
At this tilted maximiser we get
$$
 E[B+N]-r_*L
 \ge a EG-8a^{3/2}Em-4u EB
 \ge (a/2)EG-8a^{3/2}r_* L.
$$
The second step uses $B+m=G+r_*L$ and $u\le a^{3/2}$. Integrating
the slopes of the finite piecewise linear maximum gives
$$
 E[H(0)-H(q)]/q\ge (1-8a^{3/2})r_*L .
 \tag{8}
$$
Indeed the negative derivative is $D_S$ at a winning $S$ almost
everywhere, and the finite maximum of $|D_S|$ is integrable for
each menu. If the score deficit of a candidate $S$ at zero is $e$,
testing it at $q$ gives $D_S\ge[H(0)-H(q)-e]/q$.

### Uniformity over the trees

A fixed tree has at most $4^m$ prunings into $m$ bins. The shape
determines the pruning, and a traversal records $2m-1$ binary decisions.
For each fixed pruning $N$ is chi-squared with $m$ degrees of freedom.
The exponential Markov bound gives $P(N<m/128)\le(e/128)^{m/2}$,
where $e$ here is Euler's number. Since $4\sqrt{e/128}<1$, the
largest $m>256L$ violating $N\ge m/128$ anywhere in the collection
has exponentially small expectation (take zero if none). This follows
by summing $m(4\sqrt{e/128})^m$ and multiplying by the number of trees.

When $m>256L$ and $N\ge m/128$ we have
$D_S\ge (1-128\beta)(B+N)>L$. When $m\le256L$ and $B>2L$,
$D_S\ge(1-\beta)2L-256\beta L>L$. It thus suffices to work on
menus trimmed deterministically to $B\le2L$, $m\le256L$, dropping
empty menus. A retained candidate's deficit can only decrease.
Equation (8) holds for these menus too.

Here is an exponential concentration bound for $H(u)$ on any trimmed
menu. Work in finite-dimensional standard Gaussian coordinates $Z$
spanning all bin indicators and residual signals in that menu. At
differentiability points the gradient from a winning score satisfies
$$
 \|\nabla H(u)\|^2\le 4(2L+\max_S N(S)),
$$
since the residual signal is orthogonal to its bin space. By the
counting bound and the chi-squared moment at $1/4$,
$$
 E\exp(\max_S N(S)/4)\le\sum_{1\le m\le256L}4^m 2^{m/2}
 \le \exp(C L)
$$
for an absolute $C$ and $L\ge1$.

For $H=H(u)$ and any real $z$, Gaussian rotation gives
$$
 E e^{z(H-EH)}\le E\exp\!\left(\pi^2z^2\|\nabla H\|^2/8\right).
$$
First replace the mean by an independent copy using Jensen. Join
the two inputs by $Z\cos v+Z'\sin v$, $0\le v\le\pi/2$, and apply
Jensen to the integral of the derivative along this arc with uniform
measure. At each angle the velocity is an independent standard
Gaussian relative to the input. Its Gaussian moment gives the claim.
The maximum of finitely many quadratics is locally Lipschitz, so
the arc is absolutely continuous and the gradient formula holds for
almost all angles almost surely by Fubini.

For sufficiently small $|z|$ the preceding two estimates give
$E e^{z(H-EH)}\le\exp(C' z^2 L)$ by concavity of powers in $[0,1]$.
Consequently deviations exceeding $\epsilon L$ in either direction
have exponentially small probability for each fixed $\epsilon>0$.
Take a union bound at $0,q$ over the collection and use (8). Since
$q$ is fixed and the chosen deficit is $o_P(L)$,
$$
 D_{\widehat S}/L\ge (1-8a^{3/2})r_*-o_P(1).
 \tag{9}
$$
This holds in expectation with $o(1)$ as well. On $m\le256L$ the
left side is at least $-256\beta$. The only additional negative
part is bounded by $\beta/L$ times the exceptional count above.

These conclusions are uniform over $a\in[0,1/256]$. Indeed take
a finite mesh of positive $a$ including the right endpoint, round
$a$ up using $G\ge0$ and then let the mesh size tend to zero.
In (9) choose $\sqrt a=\min(W_L,1)/32$, and in its mean version
choose $\sqrt a=\min(w_L,1)/32$. This proves (7).

## Why preassigned trees miss the free optimum

**Theorem (Paper).** In the [unit-slope experiment](homogeneous-gap.md#the-experiment)
fix $\delta>0$ and $\lambda\ge0$. Let $F$ be fitted squared energy
minus $\lambda$ times the bin count, and $F^*$ its maximum over
**all** partitions of $[0,L]$ with widths at least $\delta$. There
are $c_1,c_2>0$ depending only on $\delta,\lambda$ such that for any
fixed $C\ge0$ and any deterministic list of at most $e^{CL}$ feasible
partitions, with probability tending to one,
$$
 F^*-F(\pi)\ \ge\ c_1 e^{-c_2 C} L
 \quad\text{for every partition $\pi$ on the list.}
 \tag{10}
$$
The conclusion holds for all feasible prunings of $e^{CL}$ preassigned
binary trees as well, after changing $c_1$. An independent AI agent
refereed the proof. No human has read this.

This is a bound on **fitting score**. It rules out applying (7) by
covering the unrestricted near maximisers with a small family of
trees. It gives no ordering of the true losses for the two searches.

### Three peaks force a movable cut

Use disjoint complete blocks of length $T=26\delta$. In a block
starting at $a$ work with
$$
 y(t)=Y(a+t)-Y(a)-at=t^2/2+W(a+t)-W(a).
$$
Subtracting an affine function leaves comparisons between partitions
of the same interval unchanged. Call the block successful if $y$ is
within one in supremum norm of the sum of three triangular tents.
Their centres are $5\delta,12.5\delta,20\delta$, each tent has height
$A>2$ and falls linearly to zero at distance $\delta/16$. Use the open
intervals of positivity as the three windows. Take $A$ so large that
$$
 2(A-2)^2/(3\delta)-24/\delta-3\lambda\ge1.
$$
Full support of Brownian motion on continuous paths starting at zero
gives common success probability $p>0$. Disjoint blocks use independent
increments.

In a successful block, if a partition misses a window, we can improve
its penalised score by at least one. Starting from the missed centre,
look on each side for the nearest partition point at distance at
least $\delta$. Keep
it as an anchor if its distance is at most $3\delta$. Otherwise
insert an anchor at distance $2\delta$. This insertion respects the
floor since there was no point at distance in $[\delta,3\delta]$ on
that side. Inserting the anchors loses at most $2\lambda$ since
splitting increases or preserves the fitted energy.

Between the anchors all old ordinates of $y$ at partition points
have absolute value at most one, including the anchors. No other
window is this close. There are at most six bins, so their fitted
energy computed with $y$ is at most $24/\delta$. Replace all
intermediate cuts by the missed centre. The two resulting bins have
lengths in $[\delta,3\delta]$ and earn at least $2(A-2)^2/(3\delta)$.
The replacement costs at most one additional price, proving the claim.

Now fix a deterministic partition hitting all three windows. The
distance between the middle and last hits lies in
$[59\delta/8,61\delta/8]$. There are at most seven gaps between them,
so one gap has length at least $\delta+3\delta/56$. Choose such a
gap deterministically. Its left endpoint $x$ has a predecessor in
the block because of the first hit. Moving $x$ right by any
$u\in[0,\delta/20]$ is feasible.

### Small probability of missing the improvement

Let $m_l,m_r$ be the two adjacent heights computed from $y$ before
the move, and put $D=m_l-m_r$. By the tangent inequality for the
convex function $(z,l)\mapsto z^2/l$, the increase is at least
$$
 2D[y(x+u)-y(x)]+u(m_r^2-m_l^2).
$$
On success both heights have magnitude at most $M=2(A+1)/\delta$.
Write $B_u=W(a+x+u)-W(a+x)$. The best gain from this move is at least
$$
 2|D|\sup_{0\le u\le\delta/20}
       \{\operatorname{sgn}(D)B_u-(T+M)u\} .
$$
Here $D$ is unconditionally normal with variance at least $2/T$
since both intervals are fixed and contained in the block. For
$0<\epsilon<1$, the probability of success with gain below
$\epsilon$ is at most
$$
 P(|D|<\sqrt\epsilon)+
 2P\left(\sup_{0\le u\le\delta/20}(B_u-(T+M)u)
                    \le\sqrt\epsilon/2\right)
 \le K\sqrt\epsilon .
$$
We took a union over both signs, without conditioning the increments
on the heights or on success. The first bound on small intervals
uses the normal density. For the second, reflection with drift gives
the distribution function of the supremum up to $t$ with drift $-b$,
at $z\ge0$, as
$\Phi((z+bt)/\sqrt t)-e^{-2bz}\Phi((bt-z)/\sqrt t)$.
It vanishes at zero with bounded derivative nearby. Thus $K\ge1$
can be chosen independent of the deterministic partition. The missed
window case has no such failure.

### Counting the successful changes

Put $n=\lfloor L/T\rfloor$. With probability tending to one there
are at least $pn/2$ successes. For any fixed candidate the tests
for success without a gain of $\epsilon$ use only increments in the
individual blocks and are independent. Hence the probability that
some candidate has at least $pn/4$ such failures is at most
$$
 e^{CL}2^n(K\sqrt\epsilon)^{pn/4},
$$
provided $K\sqrt\epsilon<1$. Take
$\epsilon=K^{-2}\exp[-8(2TC+\log 2+1)/p]$. Since $L\le 2Tn$
eventually, this bound tends to zero. Every candidate then admits
gains of at least $\epsilon$ on at least $pn/4$ blocks.

These improvements can all be made in one partition. Insert all
needed anchors first, paying at most the price already allowed for
each insertion, even if one original bin crosses several blocks.
All remaining changes act on disjoint interiors between retained
points within the blocks. The total gain is at least $pn\epsilon/4$,
which gives (10) with
$$
 c_1=\frac{p}{8TK^2}e^{-8(\log 2+1)/p},\qquad c_2=16T/p .
$$

Finally all feasible prunings of a fixed tree use a subset of the
cuts in their common refinement, itself feasible. There are at most
$2^{L/\delta}$ such subsets. Replacing $C$ by $C+(\log 2)/\delta$
proves the assertion for trees.
