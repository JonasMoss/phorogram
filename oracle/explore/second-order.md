# The second-order term for free bins

*Written by an AI agent. No human has read this. A second AI agent has read the proofs in section 1 and found them correct. The conjectures have not been checked independently. No literature search was done for this note. It expands on [open problem 8](../open-problems.md#a-the-next-term).*

## The answer

Notation as in the [survey](../survey.md#1-the-natural-length): $L_*$ is the least loss after the data, $J=\int(f|f'|)^{2/3}$, $C\approx0.220$, and $\ell(x)$ is the natural length.

**1. The oracle.** For smooth $f$ with finitely many critical points $c$ inside $(0,1)$, all with $f''(c)\ne0$, we expect
$$
n^{2/3}\,\mathbb EL_*=CJ+D(f)\,n^{-1/3}+o(n^{-1/3}),
$$
$$
D(f)=\underbrace{e\,[f(0)+f(1)]}_{\text{ends}}\;-\underbrace{\int f^2}_{\text{known mass}}+\;\underbrace{d\int|f'|}_{\text{whole observations}}+\;\underbrace{q\sum_cf(c)}_{\text{critical points}}
$$
with absolute constants $e=0.265\pm0.001$, $d\approx0.06\pm0.02$ and $q\approx-0.05\pm0.03$ (**Conjecture**, constants by **Simulation**). Only the mass term has a proof. For $\frac12+x$ the parts add up to $-0.49$, and samples give $-0.46\pm0.03$.

**2. Rules.** Let a rule take the partition whose histogram is closest to a pilot $g$. If $g$ has nearly the right slope, and its error changes slowly compared with $\ell$, then
$$
n^{2/3}\,\mathbb E[L(\widehat H)-L_*]\approx\chi\int_0^1f^{2/3}|f'|^{-4/3}\,\mathbb E(g'-f')^2\,dx,\qquad\chi\approx2.6 .
$$
(**Conjecture**, tested by simulation.) So the excess is quadratic in the error of the *slope*. There is no linear term, and the pilot's height does not matter. For $f$ with two derivatives the best order is $n^{-2/5}$. That is *smaller* than $n^{-1/3}$. So for good pilots $D(f)$ comes first, and it is the same for all of them. The excess is what ranks the rules.

**3. In practice** the constant $\chi$ rules, not the exponent. An error of 10 percent in the slope costs 10 percent of the loss or more. At $n=500$ the best of our general pilots loses 50 to 240 percent against the oracle, and at $10^5$ between 4 and 70 percent. [Table](#5-what-a-practitioner-gets).

## 1. What is proved

All of this is **Paper**, and short.

Write $\delta=g-f$. Let $\bar f_I$ be the mean of $f$ in the bin $I$, and $\varepsilon_I$ the share of observations in $I$ minus its probability. So the loss is $L(P)=\sum_I\bigl[\int_I(f-\bar f_I)^2+\varepsilon_I^2/|I|\bigr]$.

**Proposition 1 (what the pilot changes).** *Up to a term that is the same for all partitions, $\int(H_P-g)^2=L(P)+2R(P)$ with*
$$
R(P)=\sum_I\int_I(\delta-\bar\delta_I)\bigl[(f-\bar f_I)\,dx+d(F_n-F)\bigr].
$$
*If $\widehat P$ is best for $g$ and $P_*$ for $f$, then $0\le L(\widehat P)-L(P_*)\le2[R(P_*)-R(\widehat P)]$.*

*Proof.* $\int(H_P-g)^2=\int(H_P-f)^2-2\int(H_P-f)\delta+\int\delta^2$. On a bin $H_P-f=(\bar f_I-f)+\varepsilon_I/|I|$. So
$\int_I(H_P-f)\delta=-\int_I(f-\bar f_I)(\delta-\bar\delta_I)+\varepsilon_I\bar\delta_I$, and $\varepsilon_I\bar\delta_I=\int_I\delta\,d(F_n-F)-\int_I(\delta-\bar\delta_I)\,d(F_n-F)$. The sum of $\int_I\delta\,d(F_n-F)$ does not depend on $P$. For the second claim compare both partitions under both scores. $\square$

So only the change of $\delta$ *within* bins matters, which is its slope. And the oracle is a minimum, so no correlation between pilot and noise can make the excess negative.

**The local model.** Take the line $f(u)=u$ plus Brownian motion $W$ on $[0,T]$, with $u$ in natural lengths, and a pilot with slope $1+\eta$. For a bin of length $h$ and midpoint $m$ put $M_I=\int_I(u-m)\,dW$. The cost is $c(P)=\sum[\frac{h^3}{12}+\frac{(\Delta W)^2}h]$, and the pilot minimizes $c+2\eta Q$ with $Q=\sum[\frac{h^3}{12}+M_I]$. Let edges lie on a finite mesh, so that the minima exist.

**Proposition 2 (no linear term).** *Let $V(\eta)=\mathbb E\min_P(c+2\eta Q)$ and $X(\eta)=\mathbb E[c(P_\eta)-c(P_0)]$. Then $V$ is concave, and*
$$
X(\eta)=V(\eta)-V(0)-\eta V'(\eta)=\int_0^\eta\bigl(V'(s)-V'(\eta)\bigr)ds\ge0 .
$$
*$X$ does not decrease as $|\eta|$ grows, and $X(\eta)=o(\eta)$.*

*Proof.* $V$ is a mean of minima of linear functions. Two partitions have costs that differ by a nonconstant polynomial in the Gaussian increments, so almost surely there are no ties, for each $\eta$. Hence $V'(\eta)=2\mathbb EQ(P_\eta)$, which gives the first formula. $V'$ is continuous by dominated convergence and decreasing, which gives the rest. $\square$

If $V$ has a second derivative at $0$, then $X(\eta)=\chi_T\eta^2+o(\eta^2)$ with $\chi_T=-\frac12V''(0)$. That this holds, with $\chi_T/T$ convergent, is **Conjecture**.

**Proposition 3 (half the slope).** *If $\eta<-\frac12$, the loss of the pilot's choice divided by $T$ tends to infinity in probability as $T\to\infty$.*

*Proof.* We may shift the pilot so that it meets $f$ in the middle. Its distance to the single bin is at most $|1+\eta|T^{3/2}/\sqrt{12}+O_P(1)$. A histogram with loss at most $KT$ has distance at least $|\eta|T^{3/2}/\sqrt{12}-\sqrt{KT}$ to the pilot. For $\eta<-\frac12$ and large $T$ this is more. $\square$

So if the pilot has less than half the true slope over many natural lengths, it prefers bins that are far too long.

**Proposition 4 (Bayes rules are pilot rules).** *Put any prior on the densities in $L^2[0,1]$ with $\mathbb E\int f^2<\infty$, and let $\hat g$ be the posterior mean. Among the rules that pick from a countable list of partitions, the least Bayes risk belongs to the histogram closest to $\hat g$, if it exists. With $L_*$ the least loss in the list, the Bayes excess over the oracle is*
$$
\mathbb E\min_P\int(H_P-\hat g)^2+\mathbb E\int(f-\hat g)^2-\mathbb EL_* .
$$

*Proof.* Given the sample, $\mathbb E\int(H_P-f)^2=\int(H_P-\hat g)^2+\mathbb E\int(f-\hat g)^2$. $\square$

This is elementary, but it says that pilots are not one trick among many. It also turns lower bounds for the slope into lower bounds for rules.

**Proposition 5 (the known mass).** *Let $L^W$ be the loss with the noise $n^{-1/2}W(F)$, and $L^B$ with the bridge $n^{-1/2}(W(F)-F\,W(1))$. Always $\mathbb E\min L^W-\mathbb E\min L^B\le\frac1n\int f^2$. Under the hypotheses of [Proposition 3 there](../simplify/other-views.md#a-rate-in-theorem-31) the difference is $\frac1n\int f^2\,(1+o(1))$.*

*Proof.* Write $W(F)=B+FZ$, with $Z$ standard normal and independent of the bridge $B$. Then
$$
L^W(P)=L^B(P)+\frac{2Z}n\sum_I\bar f_I\Delta_IB+\frac{Z^2}n\int\bar f_P^2 .
$$
Insert the best partition for $B$. It does not depend on $Z$, so the middle term has mean zero, and $\int\bar f_P^2\le\int f^2$. For the other direction insert the best partition $P_W$ for $W$. The sum is $\int f\,dB-a(P_W)$ with $a(P)=\sum_I\int_I(f-\bar f_I)\,dB$. The first part has mean zero after multiplication by $Z$. The second is small, $O(n^{-1/6}\sqrt{\log n})$, by the integration by parts in the [referee report](../reviews/views-referee.md#what-limits-the-exponent). And $\int f^2-\int\bar f_{P_W}^2$ is at most the loss. $\square$

## 2. The next term of the oracle

**Ends** (**Simulation**). In the local model let the least cost on $[0,T]$ be $CT+2e+o(1)$. One does not need $C$ to find $e$: on the same noise, compare the best partition with the best one that has a cut at $T/2$. This gives $2e=0.530\pm0.001$, the same on all meshes. By subadditivity $2e\ge0$. So the ends *raise* the loss. An end at $x$ counts $f(x)/n$, which gives $n^{-1/3}f(x)$ after scaling. At an end where $f=0$ nothing is left.

**Known mass.** Proposition 5. In samples, the oracle with a Poisson number of observations loses more than with $n$, on the same points. The difference times $n^{1/3}$ was, at $n=1000$,

| $f$ | Simulation | $\int f^2$ |
|:--|--:|--:|
| $\frac12+x$ | $1.06\pm0.02$ | $1.083$ |
| $3x^2$ | $1.74\pm0.03$ | $1.8$ |
| $1+\frac12\sin2\pi x$ | $1.08\pm0.02$ | $1.125$ |

**Whole observations.** The skewness of the counts drops out at this order (**Conjecture**). The cost does not change if the noise changes sign, and skewness is odd. But something else remains. A count is a path with jumps, and its extremes are a little smaller than those of Brownian motion. The best edges sit at such extremes. The effect is a fixed number of observations, so in a natural length with $\mu=nf\ell$ observations the cost rises from $C$ to about $C+d\mu^{-1/2}$. Here
$$
n^{2/3}\int\frac fn\,\frac{d}{\sqrt{nf\ell}}\,\frac{dx}\ell=d\,n^{-1/3}\int\theta^{3/2}f^{1/2}dx=d\,n^{-1/3}\int|f'| .
$$
So the term is the total variation of $f$. In the local model with Poisson counts $(\text{cost}-C)\sqrt\mu$ is $0.06$ at $\mu=8$ and $16$ and $0.05$ at $\mu=32$ (**Simulation**). Its error comes mainly from $C$. For edges on a mesh the same number is about $0.21$, which is the [square root law](../survey.md#what-each-limit-costs) for allowed edges.

**Slowly varying coefficients** drop out (**Conjecture**). A cost that is linear in the gradient of the coefficients changes sign under reflection, and the local model is symmetric. What remains is of relative order $n^{-2/3}$. The same holds for the curvature of $f$ where $f'\ne0$.

**Critical points.** At $f'(c)=0$, $f''(c)\ne0$ the natural length is not small compared with the distance to $c$. There is a zone of width about $n^{-1/5}$ that costs a fixed multiple of $f(c)/n$. That is the order $n^{-1/3}$ again, and after a change of units the constant $q$ is the same for all $f$. A model with $f=f_0+\frac12x^2$ gave $q$ between $-0.09$ and $0.01$, depending on mesh and length (**Simulation**). A corner of $f$, or the end of a flat piece, should give a term of the same order with another constant.

**The sum against samples** (**Simulation**). The fourth column compares $n=300$ and $n=3000$, and does not use $C$. In the third, the error of $C$ adds up to $\pm0.024J$.

| $f$ | Ends, mass, observations, critical points: sum | From $n=1000$ and $C=0.2198$ | Without $C$ |
|:--|:--|--:|--:|
| $\frac12+x$ | $0.53-1.08+0.06+0=-0.49$ | $-0.47\pm0.01$ | $-0.46\pm0.03$ |
| $3x^2$ | $0.80-1.80+0.18+0=-0.82$ | $-0.79\pm0.03$ | $-0.80\pm0.06$ |
| $1+\frac12\sin2\pi x$ | $0.53-1.13+0.12-0.10=-0.58$ | $-0.51\pm0.02$ | $-0.55\pm0.04$ |

So the formula agrees with three rather different densities. $D$ need not be negative by this formula, but for these three the known mass wins.

## 3. The excess of a pilot

**Slope error that changes slowly** (**Simulation**, mesh $\frac1{64}$). The excess $X(\eta)$ per natural length, to be compared with $C\approx0.22$:

| $\eta$ | $0.02$ | $0.05$ | $0.1$ | $0.2$ | $0.4$ | $1$ | $5$ |
|:--|--:|--:|--:|--:|--:|--:|--:|
| Pilot too steep, $+\eta$ | 0.0010 | 0.0058 | 0.020 | 0.061 | 0.14 | 0.30 | 0.44 |
| Pilot too flat, $-\eta$ | 0.0011 | 0.0078 | 0.034 | 0.17 | 1.6 | | |

* *It is quadratic near zero.* $X/\eta^2$ is about $2.6$ at $0.02$, and the mean over both signs is $2.7$ at $0.05$.
* *It is lopsided.* A pilot that is twice too steep costs about as much as one that is a quarter too flat. At $\eta=-\frac12$ the excess explodes, as Proposition 3 says.

**Near-ties give the power 2, not another one.** For $\eta=0.02$ already a third of the axis has other bins than the oracle, and for $0.05$ two thirds (on this mesh). This share is at first proportional to $|\eta|$. So the gap between the best and the second best local choice has a positive density at zero. A switch happens with probability of order $|\eta|$ and costs order $|\eta|$. Together that is $\eta^2$. Edges at extremes of the noise do not spoil this. Moving such an edge changes the noise term and the pilot's term in the same proportion, so the extreme stays where it is.

**Error that changes fast.** Now let the slope error be a wave $\sqrt2\,\eta\sin(\omega u)$ with $u$ in natural lengths. Then the excess is $\chi(\omega)\eta^2$ with (**Simulation**)

| $\omega$ | 0.1 | 0.25 | 0.5 | 1 | 2 | 4 | 8 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| $\chi(\omega)$ | 2.6 | 2.4 | 1.7 | 0.81 | 0.24 | 0.044 | 0.008 |

So fast errors count little. For a stationary slope error with spectrum $S$, nearly independent of the noise in the same place, we expect the excess
$$
\frac1\pi\int_0^\infty\chi(\omega)\,S(\omega)\,d\omega\quad\text{per natural length.}\qquad(1)
$$

**The moving least squares line.** A [table elsewhere](../notes/string-optimality.md#31-rules-with-a-fixed-window) has an excess of $1.4$ to $1.7$ times $\kappa^{-2}$ for a line fitted in a moving window of $\kappa$ natural lengths, where the bound gives only $\kappa^{-1/2}$. Formula (1) explains both the exponent and the constant.

* The variance of the fitted slope is $12\kappa^{-3}$. That would give $\kappa^{-3}$. But the pilot is not made of these lines. It is their value at the centre, which is the mean of the data in the window. Its error is $\frac1\kappa[W(u+\frac\kappa2)-W(u-\frac\kappa2)]$.
* Over the length of a bin this moves like $\frac{\sqrt2}\kappa$ times a *new* Brownian motion, which has nothing to do with the local noise. An independent Brownian error $\epsilon B$ costs $\chi_B\epsilon^2$ with $\chi_B\approx0.80$ (**Simulation**), and $\frac1\pi\int\chi=0.78$ agrees. So the excess is $2\chi_B\kappa^{-2}\approx1.6\,\kappa^{-2}$.
* A kernel without jumps has no such rough part. For the Epanechnikov kernel $\frac3{2\kappa}(1-4u^2/\kappa^2)$ the slope variance is also $12\kappa^{-3}$, and the excess tends to $12\chi\kappa^{-3}\approx31\kappa^{-3}$.

| Window $\kappa$ | 4 | 8 | 16 | 32 |
|:--|--:|--:|--:|--:|
| Moving line, simulated | 0.088 | 0.0250 | 0.0063 | 0.0016 |
| Formula (1) | 0.090 | 0.0245 | 0.0062 | 0.0015 |
| $1.62\,\kappa^{-2}$ | 0.101 | 0.0253 | 0.0063 | 0.0016 |
| Epanechnikov, simulated | 0.117 | 0.0297 | 0.0055 | 0.0008 |
| Formula (1) | 0.127 | 0.0308 | 0.0056 | 0.0008 |

Nothing in formula (1) was fitted to this table.

## 4. Orders, and what is best possible

All of this is **Conjecture**. Let $f\ge a$ and $|f'|\ge a$ on $[0,1]$, and let $f$ have smoothness $\beta>1$. An estimate of $f'$ with bandwidth $b$ has squared error $b^{2(\beta-1)}+\frac1{nb^3}$.

| Pilot | Scaled excess | For $\beta=2$ |
|:--|:--|:--|
| Smooth kernel or spline that is right at the ends | $n^{-2(\beta-1)/(2\beta+1)}$ | $n^{-2/5}$ |
| Moving mean or moving line, by (1) | $n^{-2(\beta-1)/(3\beta)}$ | $n^{-1/3}$ |
| Polynomials, $f$ analytic | nearly $n^{-1}$ | |
| Kernel with reflection, bandwidth best for the density | $n^{-1/12}$ if $f'\ne0$ at an end | |

* **When does $D(f)$ matter?** The first line is smaller than $n^{-1/3}$ if and only if $\beta>\frac74$. Then the rule has the expansion of the oracle, with the same $D(f)$. Below $\frac74$ the pilot's error dominates.
* **Reflection is expensive.** The reflected pilot is flat at the ends, so by Proposition 3 it puts one long bin there, of about the length of the bandwidth $b$. That costs $b^3$, and the best bandwidth for the density is then $b\approx n^{-1/4}$. The rule still has the limit $CJ$, but $n^{-1/12}$ is very slow.
* **Critical points.** The weight $|f'|^{-4/3}$ is not integrable at a simple zero of $f'$. If the slope error there is $s$, the zone costs $s^{5/3}$ instead of $s^2$. For $\beta=2$ and $s=n^{-1/5}$ this is $n^{-1/3}$, the order of $D(f)$.

**Is there a share?** Not in the sense of [equal bins](../entries/regular.md#one-number-describes-a-rule). There hindsight gains something of second order, and a rule gets a part $\rho$ of it, with either sign. Here the gain is of first order, and every good rule gets all of it. What is left is always a loss. The one number for a pilot is its mean squared relative slope error
$$
\bar\eta^2=\frac1J\int(f|f'|)^{2/3}\,\mathbb E\Bigl(\frac{g'-f'}{f'}\Bigr)^2,\qquad\frac{\mathbb EL(\widehat H)}{\mathbb EL_*}\approx1+\frac\chi C\,\bar\eta^2\approx1+12\,\bar\eta^2 .
$$

**The best second-order term.** By Proposition 4 no rule can have a smaller Bayes excess than the pilot $\hat g$. If the formula for the excess holds, the least worst excess over a class is $\chi n^{-2/3}$ times the minimax risk for estimating $f'$ with the weight $f^{2/3}|f'|^{-4/3}$. So the second order for histograms is a classical problem about derivatives. The best pilot for bins is the best one for the *slope*, not for the density.

## 5. What a practitioner gets

**Simulation.** Mean excess over the oracle in percent of the oracle's loss. Standard errors are at most 7 points (12 for equal bins), and 1 to 5 at $n=10^5$. Edges may lie at observations, and at $10^5$ on a mesh of about 12,000 cells. The bump is $0.7$ plus a normal density of weight $0.3$ and standard deviation $0.05$. The spline has $2^k$ pieces, the polynomial a degree up to 20, and the Gaussian kernel is reflected at the ends. Each is tuned by cross-validation.

| $f$ | Pilot | $n=500$ | $2000$ | $10^4$ | $10^5$ |
|:--|:--|--:|--:|--:|--:|
| $\frac12+x$ | spline | **98** | **53** | **27** | **4** |
| | polynomial | 218 | 99 | 41 | 9 |
| | kernel | 213 | 120 | 71 | 37 |
| | *fitted line* | 24 | 7 | 1 | 0 |
| $3x^2$ | spline | **50** | **42** | **25** | 8 |
| | polynomial | 128 | 60 | 27 | **6** |
| | kernel | 144 | 86 | 50 | 26 |
| $1+\frac12\sin2\pi x$ | spline | **131** | 120 | 75 | 45 |
| | polynomial | 204 | **116** | **51** | **11** |
| | kernel | 224 | 131 | 86 | 47 |
| Bump | spline | 1316 | **120** | not run | 79 |
| | polynomial | 329 | 206 | not run | 167 |
| | kernel | **238** | 165 | not run | **69** |
| All four | equal bins, cross-validation | 570 to 700 | 460 to 650 | 390 to 450 (three) | 310 to 540 |

* **The linear spline is a good default.** It is right at the ends, and for a slowly varying slope it is stable. Its weakness is a narrow bump: at $n=500$ it has at most 4 pieces.
* **For a wave or another analytic shape and $n\ge2000$ polynomials win.** They fail at the bump.
* **Any pilot beats equal bins chosen by cross-validation,** except the spline at the bump with $n=500$.
* **Do not make the pilot steeper on purpose.** Since flat pilots cost more than steep ones, we tried $\frac54g$ in place of $g$. It was worse nearly everywhere. At $n=10^5$ it adds about 40 points for $\frac12+x$, as $X(\frac14)/C$ predicts.
* **$D(f)$ is not what one notices.** For $\frac12+x$ it is 10 percent of the limit at $n=10^4$, and the spline loses 27 percent.

*A check of the formula.* The fitted line for $\frac12+x$ has the slope variance $144\operatorname{Var}(X)/n=11/n$. So the scaled excess should be $\chi J\cdot11/n$.

| $n$ | 500 | 2000 | $10^4$ | $10^5$ |
|:--|--:|--:|--:|--:|
| $\chi J\cdot11/n$ | 0.057 | 0.0142 | 0.0028 | 0.00028 |
| Simulated | 0.038 | 0.0123 | 0.0027 | 0.00027 |

## 6. The theorem to aim for

1. **In the local model** (the first step): $X(\eta)/T\to\chi\eta^2+o(\eta^2)$ with $0<\chi<\infty$, and $2\chi_B$ for the moving line. By Proposition 2 this is a statement about one concave function. One needs that near-ties have a bounded density. The partition law of the oracle is regenerative over long stretches, so the limit in $T$ should be the easy part. The upper bound $K\eta^2$ per unit of length is in [another note](quadratic-bound.md), refereed by a second AI agent.
2. **For densities** (harder, the best target): *if $f$ and $|f'|$ are bounded below and $f$ has smoothness $\beta>\frac74$, a rule from the sample has $\mathbb EL(\widehat H)-\mathbb EL_*=o(\frac1n)$.* So rule and oracle agree beyond the next term, although nobody has proved what this term is. This needs only the upper bound in item 1, and not the expansion. Theorem 4.1 of the survey gives much less, because it pays for the height of the pilot and for its error linearly.
3. **Sharp constants**: the excess formula, and the lower bound from Proposition 4 with a prior on slopes.
4. **The expansion with $D(f)$** is the hardest. The very short bins stand in the way, as in [form B](../open-problems.md#b-a-bound-with-a-constant), and the term $d\int|f'|$ comes precisely from the smallest scale. A proof must compare a Poisson path with Brownian motion at its extremes, and not only couple them.

## Doubts

* $d$ and $q$ are small and poorly known. The test in section 2 would not notice if $d\int|f'|$ were another functional of similar size.
* The rules for $n\le10^4$ are not in the quadratic range, so the table in section 5 does not test the orders in section 4. The exponents for the kernel with reflection and at critical points are not tested at all.
* On a finer mesh $\chi$ may be a little larger: at $|\eta|=0.05$ the mean over both signs of $X/\eta^2$ was $2.6$, $2.7$ and $2.9\pm0.1$ on the meshes $\frac1{32}$, $\frac1{64}$ and $\frac1{128}$. The first and last of these runs are in [mesh.txt](../sim/second-order/mesh.txt).

## Code

[local.cpp](../sim/second-order/local.cpp) has the local model, [finite.cpp](../sim/second-order/finite.cpp) the densities, and [spectrum.py](../sim/second-order/spectrum.py) formula (1). [run.sh](../sim/second-order/run.sh) runs all batches and [table.py](../sim/second-order/table.py) makes the [output](../sim/second-order/output.txt).
