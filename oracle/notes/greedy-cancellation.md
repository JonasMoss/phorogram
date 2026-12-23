# What cancels when a greedy cut moves?

**Status.** Sections 1–4 are paper arguments, not independently refereed. Section 5 gives an exact scaling identity and its conditional consequences for the [phase limit draft](greedy-risk.md). Section 6 reports paired simulations. No conclusion that the continuous limiting profile is constant.

For a Brownian path on $[0,L]$ and a partition $H$, write
$$
B(H)=\sum_I |I|^3/12,\quad M(H)=\sum_I (\Delta W_I)^2/|I|,\quad R=B+M.
$$
The two terms are the within-bin approximation error and the empirical mass error in local coordinates. Introduce a **training weight** $\lambda>0$. At each node greedily choose the best immediate reduction of $\lambda B+M$, including the option to stop. Always score the finished tree by $B+M$. Varying this weight isolates what changing the decisions does, while keeping the path and the scoring rule fixed. Varying the starting length also changes the relative scale of the two terms, a distinction used in section 5.

## 1. What the one-cut argument actually proves

Let $H_0$ be the best immediate decision at weight 1, $H_1$ at $1+e$, $e>0$, on the same parent. Put $b=B(H_0)-B(H_1)$ and $m=M(H_1)-M(H_0)$. The two minimization inequalities give
$$
\boxed{0\le b\le m\le(1+e)b.}
$$
Indeed $m-b\ge0$ and $m-(1+e)b\le0$. Thus the total score difference is bounded by $e$ times the component movement. For example a 5% change of weight forces at least $1/1.05$ of the larger component movement to cancel. If $b=O(e)$ the score difference is $O(e^2)$. More generally it is $o(e)$ whenever $b\to0$. On a fixed finite grid under Brownian input the best decision is unique almost surely, so the expected score difference is $o(e)$ by dominated convergence using $b\le L^3/12$. For a continuous cut the same reasoning applies at a unique optimum by compactness away from endpoints for positive gains. At zero gain one needs to exclude an interior tie or require $b\to0$.

This needs no differentiability of the Brownian path. Differentiating the objective with respect to the *location* of a Brownian cut as if it were smooth would be unjustified. The argument works also for a global minimizer over any common partition class. It even holds for a prescribed midpoint with a stop option. Freedom to optimize the location is not required for this local result.

## 2. A special cancellation at the stopping boundary

For length $l$, offset $u$ and chord residual $R_I(u)$, the weighted gain is
$$
D_\lambda(u)=\lambda lu(l-u)/4-l R_I(u)^2/[u(l-u)].
$$
Suppose every cut has nonpositive gain and equality holds at an interior $h$. Then **no cut inside either new child has positive gain**, even if we force the tied cut. On the left, the reverse triangle inequality gives
$$
|R_I(u)-(u/h)R_I(h)|\ge
\tfrac{\sqrt\lambda}{2}\{u(l-u)-(u/h)h(l-h)\}
=\tfrac{\sqrt\lambda}{2}u(h-u).
$$
Reflect for the right child. This works on an arbitrary fixed grid as well as in the continuum. Induction handles further ties. Consequently in a finite-grid parameter sweep a stop/split tie causes no jump in **training** cost at the transition. When the transition is at weight 1 this also rules out a jump in true score there. The potential first-order problem is a switch between two *positive* maximizing cuts.

## 3. Descendant gains survive a tie between cuts

At a switch, the immediate two-child costs are equal. The difference between final costs is exactly minus the difference between the improvements that the descendants subsequently make, scoring everything at the switching weight. There is no reason for those improvements to agree.

**Four cells.** Take grid $0,1,2,3,4$ and path values $(0,0,1,1/4,0)$. At weight 1 the gains at 1 and 2 both equal 3. The gain at 3 is smaller. Just below 1, the first cut is 1 and the final interior cuts are $1,3$. Just above 1, the first cut is 2 and all three interior cuts are made. The unweighted score jumps up by $33/32$. The script [check_tilt.cpp](../sim/greedy/check_tilt.cpp) checks this example.

**Even the signed expectation can change at first order on a Brownian grid.** Take four cells each of width $h$, subtract the root chord and divide the three interior heights by $h^2$ to get $x,y,z$. Costs apart from root noise have a common factor $h^3$. The density is proportional to
$$
\exp[-h^3 q/2],\qquad q=2(x-y/2)^2+y^2+2(z-y/2)^2.
$$
By reflection and sign symmetry restrict to $|x|<|z|$ and $y>0$. The left and middle gains in scaled units are $3\lambda-4x^2/3$ and $4\lambda-y^2$. The right cut cannot beat the left. At a positive switch at weight 1 we have
$$
y=\sqrt{1+4x^2/3},\qquad |x|<3/2 .
$$
Raising the weight changes the root from left to middle. Write $J$ for the extra descendant gain following the left cut minus that following the middle cut, hence the jump in total score. The two further gains after the middle cut are the positive parts of
$$
c=1/2-2(x-y/2)^2,\qquad d=1/2-2(z-y/2)^2.
$$
If $x>0$, $c>0$ on the switch surface. Cutting at 2 after 1 would gain exactly $c$, since the initial decisions tied. The greedy choice after 1 gains at least $c$. If $d>0$, the best final refinement after 1 also does at least as well as the fully split partition: it makes a second cut and can then take or leave the only remaining cut. Thus $J\ge0$ for $x>0$. At $x=0.3$, $z=y/2$ we have $q<1.24$ and $J>0.25$ since cutting at 3 after 1 alone gains $1.5[1-(z-x/3)^2]$. Both strict bounds persist on an open patch. For $x\le0$, $q\ge1.5$.

For completeness the derivative at 1 of expected unweighted score is a strictly positive prefactor times
$$
\int_{|x|<3/2,\ |z|>|x|} J(x,y,z)\exp[-h^3 q/2]\,\frac{dx\,dz}{2y}
$$
with $y$ as above. To see this, on any fixed grid the tree is piecewise constant in weight, with finitely many possible transitions. Away from a root switch between positive cuts all changes here are stop/split transitions: in a three-cell child the two cut locations have equal bias, hence their ordering is weight-independent. At every stop/split transition training cost agrees by section 2. At a crossing within $e$ of 1 its unweighted jump is thus $O_h(e)$, on an event of probability tending to zero. The remaining root crossing occurs at $y^2-4x^2/3$. Change variables from $y$ to this weight. The Jacobian is $1/(2y)$; both one-sided scores converge off subsidiary ties of surface measure zero. Dominated convergence applies by bounded gains at nearby weights and Gaussian tails. This gives the integral. The negative part is exponentially smaller than the positive patch as $h\to\infty$ (factor out $\exp[-(h^3-1)1.5/2]$ there and integrate $\exp(-q/2)$). Thus for sufficiently large $h$ the derivative is strictly positive. This counterexample concerns four coarse cells only. It rules out a general expected envelope identity for recursive greedy fitting.

## 4. The obstruction also exists with continuous Brownian cuts

Here is a weaker but grid-free statement, with $R_\lambda$ denoting the unweighted final score after training at $\lambda$ on the **same** path of length 4:
$$
\liminf_{e\downarrow0}\frac{E|R_{1+e}-R_{1-e}|}{e}>0.
$$
It concerns absolute change. Signed cancellation between paths remains possible.

Work with the Brownian bridge obtained by subtracting the chord. Let $\eta=10^{-3}$ and take a continuous template equal to 3 except for linear ramps to zero at the two ends over width $\eta$ and triangular wells centered at 1, 2, 3 with half-width $\eta$ and bottom heights $0,1,1/4$ respectively. Let $v$ be 1 on the middle well, 0 outside its doubled neighbourhood and linear in between. Consider bridges $w+a v$, where $w$ is within $10^{-4}$ uniformly of the template and $|a|\le0.01$.

For $|\lambda-1|\le10^{-5}$ only wells 1 and 2 can win. Indeed the gain on the root is $\lambda u(4-u)-4(w(u)+av(u))^2/[u(4-u)]$. The first well has maximum between 2.9999 and 3.0021, the third has maximum below 2.95, the outer ramps have bias gain below 0.005 and the high plateau loses. The middle maximum beats the first at $a=-0.01$ and loses at $a=0.01$. Its difference from the first is strictly decreasing and 7-Lipschitz in $a$, by the displayed formula. The difference increases with $\lambda$ at rate at least 0.99 in the finite-difference sense, since every middle candidate has bias gain above 3.99999 and every first candidate below 3.003. Hence an interval of $a$ of length at least $1.98e/7$ yields first-well selection at $1-e$ and middle-well selection at $1+e$.

On this interval the lower-weight cut $u$ has unweighted gain above 2.9998 and $|w(u)|<0.041$. In its right child the available cut at 3 has residual at most $0.251+0.041/(4-u)$ in absolute value. Its weighted gain is above 1.39 by substitution. The chosen cut saves at least this much in true score too, since $\lambda<1$, and further splits cannot hurt. Thus the total true gain exceeds 4.3898. The higher-weight cut has true gain at most 3.0022 by the root tie at an intermediate weight. All its descendants together can gain at most the remaining approximation error, bounded by $(u'^3+(4-u')^3)/12<1.334$ for $|u'-2|\le\eta$. This leaves a gap exceeding 0.05 regardless of how the small bins are resolved. The bounds hold for depth-truncated trees with at least two levels and pass to the full limit since training cost decreases, bias decreases, and both have limits.

Finally decompose a Brownian bridge as $w+a v$ by Gaussian projection onto $v$ in the Cameron–Martin space. The coefficient is $a=\int v'\,dW/\int(v')^2$, a nondegenerate Gaussian independent of the residual $w$. The template has projection zero since it is constant on the support of $v'$. The projection is continuous in the uniform norm here since $v'$ is a step function. Full support of the bridge therefore gives positive probability that $w$ lies in the stated tube. The independent Gaussian density is bounded below on the specified compact range. This proves the absolute-change assertion. The constructed event can be extremely rare and is not a numerical explanation of the measured effect.

## 5. Connecting this intervention to the starting phase

Let $B_1(L),M_1(L)$ now be **expected** components per length for the standard greedy tree, and $F_L(\lambda)$ the corresponding expected unweighted total per length after training at $\lambda$. Brownian scaling gives the exact continuum identity
$$
F_L(\lambda)=\lambda^{-2/3} B_1(\lambda^{1/3}L)+\lambda^{1/3}M_1(\lambda^{1/3}L). \tag{1}
$$
Indeed scaling every length by $\lambda^{1/3}$ and Brownian heights by $\lambda^{1/6}$ multiplies the cubic term by $\lambda$ and preserves the mass term. It carries all greedy decisions to those of the ordinary tree. For a mesh one must also scale its spacing, which matters when comparing to the experiments.

Assume the [proposed limiting argument](greedy-risk.md) for the two components, writing $B(s),M(s)$ for their one-periodic profiles in $s=\log_2 L$, $P=B+M$. The marked-branch argument there tracks the length and the slope separately. For $t=\log\lambda$ the limiting response is
$$
F_s(e^t)=e^{-2t/3}B(s+t/(3\log 2))+e^{t/3}M(s+t/(3\log 2)).
$$
Write $J(s)=\partial_t F_s(e^t)|_{t=0}$, interpreted as a periodic distribution if needed (differentiate against a smooth test function). Then
$$
\boxed{3J=P-3B+P'/\log 2.} \tag{2}
$$
This separates a real weight response from a change of the starting phase. No interchange of differentiation and a tree limit is needed. A local envelope cancellation at **all** phases would mean $J=0$. It would force $\bar M=2\bar B$ for phase averages, but even that stronger hypothesis would not imply that $P$ is constant. With Fourier convention $e^{-2\pi i k s}$,
$$
(1+2\pi i k/\log 2)\widehat P_k=3(\widehat B_k+\widehat J_k).
$$
Thus **if** the variable part of $J$ is small, the first risk harmonic is attenuated by $3/\sqrt{1+(2\pi/\log2)^2}\simeq0.329$ relative to the approximation harmonic. Higher harmonics are attenuated more. Flat risk requires $\widehat J_k=-\widehat B_k$ for every nonzero $k$. The local inequality in section 1 does not establish that. In particular a small mean response is not a bound on the oscillatory response.

A practical bonus follows by averaging (1) over the log phase. The response and its unique minimizer for positive components are
$$
\bar F(\lambda)=\lambda^{-2/3}\bar B+\lambda^{1/3}\bar M,
\qquad \lambda_* = 2\bar B/\bar M.
$$
The derivative at 1 is $(\bar M-2\bar B)/3$. At the optimum the mass error is twice the approximation error. In fact if the ordinary tree already nearly balances the components, the improvement available from weight tuning is only quadratic:
$$
\bar F(1)-\bar F(\lambda_*)=\bar M\,\frac{(q-1)^2(q+2)}{2},
\qquad q=(2\bar B/\bar M)^{1/3}.
$$
These claims refer to a **phase average** for the free Brownian problem. They do not assert the same optimal weight for each starting length or for sample histograms.

## 6. Direct paired test

Use a horizon $L_0 2^U$ with $U$ uniform on $[0,1]$, rounded to mesh cells. Couple all weights on the same Brownian path and use nested meshes. Always evaluate against $B+M$ per actual length. The slope estimate is the paired central difference between weights 1.05 and 0.95 divided by 0.10. This is a finite difference, not a derivative estimate with controlled truncation error.

An exploratory run with base length 64 and 900 paths gave $B=0.10359$, $M=0.19140$ at 4,096 cells/unit, suggesting $2B/M\approx1.08$. The paired slope was $-0.00466$ (SE 0.00133). We then tested weights 0.91, 0.95, 1, 1.05 and 1.09 on 3,000 fresh paths with base length 256.

| Cells/unit | Approximation slope | Mass slope | Total slope (SE) | Baseline loss | Change at 1.09 (SE) |
|---:|---:|---:|---:|---:|---:|
|64|−0.07272|+0.07061|−0.00212 (0.00041)|0.31463|+0.000100 (0.000038)|
|256|−0.07125|+0.06708|−0.00417 (0.00040)|0.30036|−0.000058 (0.000035)|
|1,024|−0.06945|+0.06443|−0.00502 (0.00037)|0.29398|−0.000156 (0.000035)|

At 1,024 cells/unit, the two slopes cancel by about 93% relative to the larger movement. Increasing weight from 1 to 1.05 saves 0.003335 in approximation error, spends 0.003174 in mass error and saves 0.000162 in total (paired SE 0.000026). This is a **0.055%** reduction in risk. At 1.09 the sign of the benefit changes on the coarsest mesh. These experiments suggest a small departure from first-order cancellation on average. They do not justify recommending a universal correction. In particular finite boundaries and the mesh term in (1) confound direct tests of the continuum balance.

For implementation with an arbitrary pilot $g$, width $w$, empirical mass $m$ and pilot mass $p$, use edge score $[m^2-2mp+(1-\lambda)p^2]/w$. This follows by dropping the additive $\lambda\int g^2$. Empirical heights are unchanged. For the affine cut formula, the gain for the **weighted** training rule is the ordinary gain plus $(\lambda-1)$ times the reduction in within-bin pilot variance. Merely multiplying the fitted slope in the old unweighted rule is not equivalent.

[Experiment source](../sim/greedy/tilt.cpp) · [Paired results](../sim/greedy/tilt.csv) · [Reproduction](../sim/greedy/README.md)
