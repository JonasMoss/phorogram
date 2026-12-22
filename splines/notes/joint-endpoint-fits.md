# Should the endpoint powers and the shape be fitted jointly?

[Implementation](../sim/edge_joint.R) · [Setting means](../sim/edge_joint_means.csv) ·
[Population fits](../sim/edge_joint_population.csv) · [Count pilot](learning-endpoint-powers.md)

**Recommendation.** Take the global likelihood seriously as a density
estimator. Treat the fitted powers as model parameters at the chosen
resolution. They can differ markedly from the true asymptotic orders
even when the density is estimated very well. Keep the local method
as a comparator for learning the powers themselves. These tests use
linear splines, equal spans, and no cross-validation.

## Two fits

**Local.** At each end separately take the order-two dyadic count
window of the [pilot note](learning-endpoint-powers.md), capped at
half the interval. For inward distance $d\le H$ let $t=d/H$.
Fit the conditional density on the unit interval
$$
 p(t\mid a,r)=
 \frac{t^a[(1-r)(1-t)+rt]}{(1-r)/(a+1)+r/(a+2)} .
$$
Here $a$ and the slope parameter $r$ are fitted together by conditional
maximum likelihood. The opposite edge uses $b$. The denominator is the
integral of the numerator. The affine factor absorbs a first-order
variation in the background. This is the literal power-polynomial
model. We used two starts for bounded quasi-Newton optimization with
$10^{-9}\le r\le 1-10^{-9}$ and a numerical retry when required.
There is no general guarantee of a global optimum. Near $r=1$ the
polynomial can imitate an extra unit of power, a genuine weakness.
With fewer than three observations the code falls back to power zero.

**Global.** Fit the density
$$
 p(x)=\frac{x^a(1-x)^b e^{S(x)}}{\int_0^1 t^a(1-t)^b e^{S(t)}dt}
$$
in a single likelihood maximization. $S$ is a continuous linear spline
with $m$ equal spans and $S(0)=0$. Equivalently add $\log x$ and
$\log(1-x)$ to the log-spline basis and estimate all coefficients
together. This changes the link from the original weighted
least-squares phorogram. It gives positivity, normalization and a
convex problem with only $m+2$ parameters. We add one uniform
pseudo-observation, meaning the integral of the log density under
the uniform law, to stabilize empty regions. All estimated powers in
both methods are restricted to $[-0.49,4]$ as in the count experiment.
The floor protects square integrability but still permits very large
squared losses.

~~~r
source("sim/edge_exponents.R")
source("sim/edge_joint.R")
joint <- ep_global(x)
joint$power
ep_density(joint, seq(.001,.999,length.out=999))
local <- ep_local(x)
local$power
local_l2 <- ep_weighted(x, local$power)
local_log <- ep_global(x, fixed=local$power)
~~~

For a controlled comparison, the log-spline likelihood can also fix
the powers identified by another method. Separately, the reference
least-squares fits use the original hat basis, set negative nodal
coefficients to zero and renormalize. This convenient positivity
correction differs from projection in physical $L^2$. In the data
files Joint denotes the direct global fit. Global denotes using its
powers in weighted least squares. LogLocal and Local use the local
powers in the corresponding two density fits. Plain fixes both powers
at zero. Known uses the true powers. Fine doubles the number of spans
of the joint search. All least-squares refits use the original grid.

## Paired experiment

We used 200 independent samples for each of eight densities and
$n=250,1000,5000$, giving 4,800 draws. Every fit saw the same sample
within a replication. The grid size was $\operatorname{round}(n^{1/5})$
giving 3, 4 and 5 spans. This fixed choice isolates the power question.
The targets are defined in [the study code](../sim/edge_joint_study.R).
Writing $B_{ij}$ for a beta density of shapes $i,j$, they include
uniform, $1/2+3x(1-x)$, a density proportional to $x^{-0.3}(1+2x)$,
$B_{0.65,0.75}$, $B_{3,2}$, the equal mixture of $B_{0.75,2}$ and
$B_{1.75,2}$, a two-peak mixture $0.2+0.4B_{5,13}+0.4B_{13,5}$ and
a shoulder mixture $0.1+0.63B_{2,20}+0.27B_{10,2}$.

**Exponent recovery.** RMSE pools both endpoints over all draws.
The old order-two count method gave 0.956, local 0.473, global 0.683
and doubled-grid global 0.744. A deliberately misspecified single beta
fit by moments surprisingly gave 0.297, the smallest on this small
catalogue. But on the shoulder it always assigned the lower bound
to the left power, and on the bump it tends to 0.375 instead of zero.
Its weighted least-squares refit gave arithmetic mean ISE 2.68.
Low pooled power RMSE alone is a poor objective for density estimation.

On the bump the left-power means at $n=1000$ were 0.382 (beta moments),
0.281 (count), 0.088 (local), 0.097 (global) and 0.073 (fine global).
At $n=5000$ local gave 0.142 and global 0.057. The dyadic local window
has discrete jumps. For two genuine poles the pooled power RMSE was
0.081 locally and 0.093 globally.

**Density estimation.** Each setting-specific MISE is the mean of 200
integrated squared errors. Below, ratios are geometric means over the
24 settings of joint MISE divided by comparator MISE. Smaller than one
favors the joint estimator. The last column drops the three settings
of the influential shoulder mixture after inspecting the results.

| Comparator | Average ISE | Joint / comparator | Joint wins | Ratio without shoulder |
|---|---:|---:|---:|---:|
| Joint log spline | 0.0318 | 1 | — | 1 |
| Local powers, same log spline | 0.1429 | 0.451 | 14 | 0.721 |
| Local powers, weighted least squares | 0.1047 | 0.601 | 13 | 0.946 |
| Global powers, weighted least squares | 0.1307 | 0.570 | 12 | 0.969 |
| Zero powers, same log spline | 0.0952 | 0.379 | 15 | 0.566 |
| True powers, same log spline | 0.0724 | 1.125 | 5 | 1.958 |
| Count powers, same log spline | 0.4759 | 0.219 | 19 | 0.324 |
| Zero powers, linear least squares | 0.0749 | 0.444 | 15 | 0.636 |

The paired delta-method 95% Monte Carlo interval for the joint versus
local log-spline ratio is 0.430–0.472. This measures sampling noise
on this catalogue only. Dropping both the shoulder and bump gives
0.969 for that comparison, and 1.047 against local weighted least
squares. Those omissions are sensitivity diagnostics. They show how
much of the headline gain comes from a few cases. Doubling the global
grid increased geometric mean MISE by about 29%, although it helped
the two-peak target. The known exponents can lose because they constrain
the finite-dimensional model. They are not oracle density fits.

**The shoulder diagnosis.** To isolate approximation effects, refit
using population moments without any pseudo-observation. The left
power is truly zero. At 4, 16 and 64 spans the fitted power is 1.089,
0.935 and 0.774, whereas ISE falls from 0.00262 to 0.0000886 to
0.0000162. The discrepancy is concentrated on a very short interval.
A model can use a wrong power to reproduce a steep rise when its
first span is too wide. For the simple bump the analogous powers
fall from 0.0743 to 0.00814 to 0.000602.

![Population fits and the apparent power at the left edge](../sim/edge_joint.png)

## Why a global fit can learn the powers

The empirical criterion for fixed powers in the
[reference-measure fit](weighted-phorograms.md) uses a different measure
for each pair of powers. Here we compare every candidate by likelihood
with respect to the same $dx$. Conditional on the grid, the sufficient
statistics are the two sample averages of $\log X,\log(1-X)$ and the
empirical hat-function averages. In particular this method needs the
observations strictly inside the interval. A rounded zero or one requires
a rounding model or a grouped likelihood.

**Proposition (fixed grid).** With fixed $m$ the exact negative log
likelihood is strictly convex after removing the additive constant in
$S$. The same holds with the one uniform pseudo-observation. With that
pseudo-observation and a compact exponent box inside $(-1/2,\infty)^2$,
a unique joint fit exists. The powers are identifiable within this family.

**Proof.** With one height fixed, write the log unnormalized density
as $\eta=\theta^\top T$ for the sufficient statistics. The Hessian of
$\log\int e^\eta$ is the covariance matrix of $T$ under the candidate.
A linear combination constant almost everywhere has zero log coefficients
by the limits at the two ends. The remaining linear spline must be
constant and the fixed height makes it zero. Thus the Hessian is
positive definite. For existence see the coercivity bound below.

**Proposition (growing grid).** Let
$f_0\propto x^{a_0}(1-x)^{b_0}\exp S_0(x)$, $S_0\in C^2[0,1]$, with
the true powers inside the fixed compact box. Use equal spans of width
$h=1/m$ with $m\asymp n^{1/5}$ and the exact global log likelihood plus
one uniform pseudo-observation. Then
$$
 H^2(\widehat f,f_0)=O_P(h^4+m\log n/n),\qquad
 |\widehat a-a_0|=O_P\left(h^{(3-a_0)/2}\sqrt{\log n}\right)
$$
where $H^2(p,q)=\int(\sqrt p-\sqrt q)^2$. The analogous right-end
bound replaces $a_0$ by $b_0$. This gives consistency at each end with
power below 3, including all square-integrable poles. At or above 3
the bound is uninformative. This is a sufficient argument for the
exact objective, not a sharp rate claim or an ordinary MISE theorem.

**Proof.** Write $M=\max_i|S(i/m)|$ with $S(0)=0$, $U$ for uniform
expectation and $P_n$ for sample averaging. The criterion is
$nP_n\log p+U\log p$. The normalizer satisfies
$$
 \log Z\ge \max S-C\log(2m(1+M)).
$$
Indeed within distance $1/(4m(1+M))$ on one available side of a maximal
knot, $S$ is within one of its maximum. On a subinterval of comparable
length both endpoint distances exceed a constant times this distance.
The compact exponent bounds give the inequality. Also
$\max S-US\ge M/(2m)$ by integrating on a cell next to a minimum.
Hence the criterion is at most
$$
 C n(1+P_n|\log(X(1-X))|)+C(n+1)\log(2m(1+M))-M/(2m).
$$
This tends to minus infinity for fixed data as $M$ grows, proving
existence. Since the log moment is finite and a bounded interpolant
of $S_0$ attains criterion $O_P(n)$ in absolute value, the maximizing
$M$ is at most $n^4$ with probability tending to one.

On this polynomial box use a coordinate mesh of $n^{-12}$ including
the exponent endpoints. The log cardinality is $O(m\log n)$. Rounding
changes the total sample log likelihood by $o_P(1)$ uniformly and the
Hellinger distance by $o(n^{-1})$. To check this, the fitted expectations
of $|\log X|+|\log(1-X)|$ are $O(\log n)$ uniformly. For $t>\log 2$,
the candidate mass of $x<e^{-t}$ is at most
$C[2m(1+M)]^C e^{-\epsilon t}$ by the normalizer bound and the
lower exponent bound, and similarly at one. Integrate the tail, capped
by one. Thus exponent derivatives of $\log Z$ are $O(\log n)$ and
the heights contribute at most their maximum perturbation by partition
of unity. The same estimates bound the $L^1$ change of the density by
$O(n^{-12}\log n)$ by differentiating it, which controls squared
Hellinger distance.

The candidate $p_*$ interpolating $S_0$ at the true powers has uniform
log ratio to $f_0$ of order $h^2$, hence KL divergence and log-ratio
variance of order $O(h^4)$ by Taylor expansion and normalization.
Its uniform pseudo log likelihood is bounded. The maximizer has
$U\log\widehat f\le0$ by Jensen. Comparison with $p_*$ therefore yields
a sample log likelihood ratio to truth at least
$-O_P(nh^4+1)$, also for the nearest net point. For each net density $p$,
$$
 \mathbb E_0\exp\left(\tfrac12\sum_i\log(p(X_i)/f_0(X_i))\right)
 =(1-H^2(p,f_0)/2)^n\le e^{-nH^2(p,f_0)/2}.
$$
Markov's inequality and a union bound prove the asserted Hellinger rate.

Finally the true mass of the first cell is comparable to $h^{a_0+1}$.
Squared Hellinger distance between the conditional laws there is at
most twice the full squared distance divided by this mass, by optimizing
over the fitted cell mass. On rescaling $x=ht$, the candidate conditional
law is proportional to $t^a\exp(ct)(1-ht)^b$, where $c$ is the
change in first-cell log height. The truth is within Hellinger distance
$O(h^2)$ of the analogous model with its true exponents and
$c_0=h S_0'(0)$. The term $(b-b_0)\log(1-ht)$ can be absorbed into a
slope change up to uniform $O(h^2)$ since the powers are bounded.
After this adjustment the two-power comparison reduces to $a,c$
with a common base measure. When the conditional distance tends to
zero, the adjusted slope stays bounded, since diverging slopes concentrate
at a cell endpoint uniformly in the exponent box. On bounded parameters
Hellinger distance controls the parameter differences because the covariance
of $(\log t,t)$ is uniformly positive definite by compactness and
linear independence, and the midpoint convexity gap of the log
normalizer equals minus the log affinity. This proves
$|\widehat a-a_0|\le C(H(\widehat f,f_0)/h^{(a_0+1)/2}+h^2)$ with
probability tending to one when $a_0<3$. For $a_0\ge3$ the stated
rate follows trivially from boundedness. Reflect for the other end.

## Reproduction and checks

Run from the splines project root with base R. Optionally set EDGE_WORKERS
to the number of local workers for the simulation. The stored
[replications](../sim/edge_joint_runs.csv) use seeds specified by setting.

~~~powershell
Rscript --vanilla sim/edge_joint_check.R
Rscript --vanilla sim/edge_joint_run.R
Rscript --vanilla sim/edge_joint_report.R
Rscript --vanilla sim/edge_joint_population.R
Rscript --vanilla sim/edge_joint_plot.R
~~~

The joint optimizer uses damped Newton iterations with a two-dimensional
box-constrained step for the powers after elimination of the spline
heights. The largest projected gradient over the log fits was
$1.16\times 10^{-8}$ or less. There were no unresolved local warnings.
Integrals use 40 Gauss nodes per span and an eighth-power substitution
on the two exterior spans. Integrated squared losses additionally
correct the leading power integrals analytically, important near
$-1/2$. The first draw of every setting was checked against 72 nodes,
and additional tests cover mass, a second optimizer, a known singular
squared integral and recovery of a pure local power. The simulation
uses numerical integrals. The theoretical likelihood above uses exact
integrals.
