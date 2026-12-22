# A complexity penalty from the cost of a false split

The [single-window calculation](quarter-theory.md) produced a threshold
$c_n=(11n-3)/(4(n+1))$ approaching $11/4$. Its [unadjusted scan](quarter-pilot.md)
often refines on pure noise. Here we replace a significance level by a
loss criterion. The [implementation](../sim/quarter_hist.R) now uses this
rule by default in `quarter_hist(x, "unit")`. It uses no value of alpha.
See the [complete specification](fancy-histogram.md).

**Design principle.** Preserve the finite-sample rule when there is only
one candidate. When there are $A$ candidates, spend at most $1/A$ of
each candidate's original expected false-split loss on that candidate.
Use the most permissive symmetric upper-tail rule satisfying this for
every possible affine slope. The expected total cost on affine windows
is then at most what we would pay by applying the original rule to one
uniformly chosen candidate and charging only its affine-window loss.

Equal sharing gives a consistent rule under grouping of candidates.
For example, first allocating among $a$ equal groups and then among $b$
members uses the same fraction as allocating among $ab$ windows.
The unit of loss and the one-decision benchmark are design choices.
They do not follow uniquely from the final histogram MISE.

## 1. Charge the loss incurred after selection

Take any deterministic interval $I$ of width $H$, centered at zero in
local coordinates. The density on it is $f(u)=a+bu$ with $a>0$.
Let $s=bH/(8a)$, so $|s|\le1/4$ by nonnegativity. Count successive
quarters $N_1,\ldots,N_4$. Write
$$
 M=N_2+N_3,\quad O=N_1+N_4,\quad T=M+O,\quad D=M-O,\quad Z=D^2/T .
$$
Set $Z=0$ and never split if $T=0$. Under every such affine density
$M\mid T=t\sim\operatorname{Bin}(t,1/2)$. The cost $L$ is the realized
increase in integrated squared error against $f'$ on $I$ when replacing
one half-count slope estimate by two, as in [Theorem 5](quarter-theory.md).
Here we integrate over the window, without dividing by $H$.

**Lemma 1.** For $t>0$ the conditional cost is
$$
 \mathbb E[L\mid T=t, |D|]
 =\frac{16t}{n^2H^3}\,w_s(Z),\qquad
 w_s(z)=3+4z+15s^2(z-1).
$$

**Proof.** Write $X=N_4-N_1$ and $Y=N_3-N_2$. Given $M,O$ these
are independent signed sums, with per-observation means $3s$ on the
outer group and $s$ on the inner group by integration of the line.
Set $W=X+Y$, $R=X-Y$, $B=nH^2b/4$. In units $4/(nH^2)$ the coarse
slope is $W$, the mean of the two child slopes is $2R$, and their
half-difference is $2D$. Thus
$$
 \frac{n^2H^3}{16}L=(2R-B)^2-(W-B)^2+4D^2 .
$$
Given $T=t,D=d$, the means of $W,R$ are $s(2t-d),s(t-2d)$ and
both variances are $t-(5t-4d)s^2$. At fixed $|d|$ the two signs have
equal probability for $d\ne0$. Averaging cancels all odd terms and
gives $3t+4d^2+15s^2(d^2-t)$, as claimed. $\square$

This calculation includes the selection effect. The same counts trigger
the decision and estimate the slopes. A large noise fluctuation makes
the split both more likely and more expensive. The fixed-grid risk
difference alone misses this dependence.

## 2. The exact complexity correction

Let $Z_t=(2B_t-t)^2/t$ for $B_t\sim\operatorname{Bin}(t,1/2)$.
For $t>0$ put
$$
 F_t(z)=\mathbb E[(33+79Z_t)\mathbf 1_{\{Z_t\ge z\}}],\qquad
 C_t=\mathbb E[(33+79Z_t)\mathbf 1_{\{Z_t>c_n\}}].
$$
**Theorem 2.** For a deterministic scan of $A$ windows, refine a window
exactly when
$$
 \boxed{T>0,\qquad Z>c_n,\qquad A\,F_T(Z)\le C_T.}
$$
Among nonrandomized symmetric upper-tail rules that only remove splits
from the original decision this is the most permissive one satisfying
the stated conditional budget at each count for all affine densities.
For $A=1$ it is precisely the original finite-sample rule.

**Proof.** By Lemma 1, conditional on $T=t$, the ratio of expected costs
of a stricter tail and the original tail is the ratio of their sums
weighted by $w_s$. If the original tail is empty, there is nothing to
spend. Otherwise this ratio is largest at $|s|=1/4$. Indeed
$(z-1)/(3+4z)$ is increasing, so increasing $s^2$ gives relatively more
weight to larger $z$. Equivalently, differentiate the ratio of the two
weighted sums and compare the included upper tail to the discarded
lower slice. At the worst slope $16w_s(z)=33+79z$. Including the
observed value and all more extreme ones is therefore affordable exactly
under the displayed condition. This proves both sufficiency and
necessity within this class. $\square$

Let $\mathcal A$ be the affine members of the fixed dictionary, $I_W$
the new flag and $J_W$ the original flag. Integrate the conditional
inequalities and sum to get
$$
 \sum_{W\in\mathcal A}\mathbb E[I_W L_W]\le
 \frac1A\sum_{W\in\mathcal A}\mathbb E[J_W L_W].
$$
No independence between windows is used. This is an **additive scan
criterion**. Overlapping windows may count the same location more than
once. This sum is not the error of the merged resolution map. It also
does not measure the cost of missing true curvature.

### A consequence for spurious detections

Under the same fixed-window assumptions, the probability of even one
affine window being flagged is $O(1/\log A)$ as $A\to\infty$, uniformly
in counts. To see this, each conditional budget is at most $112/A$
in units of $F_t$, since $\mathbb EZ_t=1$. For an attainable flagged
value $z>c_n$ there is an absolute lower bound
$\Pr(Z_t\ge z)\ge \exp(-Cz)$. Here is an elementary proof.

Write $2B_t-t$ as a sum of fair signs. For $m=\lceil 8z\rceil\le t$,
divide the signs into $m$ independent blocks of sizes $k$ differing
by at most one. A block sum $S$ satisfies $\mathbb ES^2=k$,
$\mathbb ES^4\le3k^2$, so $\Pr(S\ge\sqrt{k}/2)\ge3/32$ by
Cauchy–Schwarz on $S^2$ above $k/4$ and symmetry. If every block
does this, the total is at least $\sqrt{mt/8}\ge\sqrt{tz}$ since
$k\ge t/(2m)$. If $m>t$, use all positive signs and $z\le t$.
This proves the lower bound. Since $33\Pr(Z_t\ge z)\le112/A$ for
any flagged $z$, every flag has $z\gtrsim\log A$ for large $A$.
The conditional probability of a flag is thus $O(1/(A\log A))$
by the weighted budget itself. Sum over windows. This is a bound with
no user-set error probability.

## 3. Implementation and size of the penalty

Let $j=\max(M,O)$, $j_0=\lfloor(t+\sqrt{tc_n})/2\rfloor+1$.
When $j\ge j_0$ compare $A\,U_t(j)\le U_t(j_0)$ with
$$
 U_t(j)=112\Pr(B_t\ge j)+79\frac jt(2j-t-1)\Pr(B_t=j).
$$
Indeed, writing $b_j=\Pr(B_t=j)$, the difference of consecutive terms
$j(2j-t-1)b_j$ and $(j+1)(2j-t+1)b_{j+1}$ equals
$((2j-t)^2-t)b_j$. Telescope and cancel the common two-sided factor.
This adds two binomial tails and two point probabilities per surviving
window. The [check](../sim/quarter_budget_check.R) enumerates multinomial
losses including selection and checks the most permissive
threshold satisfying the budget.

For large counts the signed contrast divided by $\sqrt t$ approaches a
standard normal. Its fourth moments are bounded, so the weighted tails
converge too. Write $\phi$ for the standard normal density and
$\bar\Phi$ for its upper tail. Integrating the normal limit gives
$$
 G(u)=224\bar\Phi(\sqrt u)+158\sqrt u\,\phi(\sqrt u).
$$
In the large-count limit for fixed $A$ the squared cutoff $u_A$ solves
$G(u_A)=G(11/4)/A$. Taking $A\to\infty$ in this **Gaussian approximation**
and using $G(u)\sim158\sqrt u\,\phi(\sqrt u)$ gives
$$
 u_A=2\log A+\log\log A+
 2\log\!\left(\frac{158}{\sqrt{\pi}G(11/4)}\right)+o(1)
 =2\log A+\log\log A+1.74133+o(1).
$$
The additive penalty relative to $11/4$ is $u_A-11/4$. The expansion is
sequential, with no claim of a joint approximation for sparse windows.
At $A=271$ the normal equation gives $15.139$. The exact rule at
$T=100,n=3125$ first fires at $|D|=40$, or $Z=16$.

## 4. Scope and paired experiment

The [quarter-pilot proof](quarter-pilot.md) allows arbitrary measurable
local selection among these four resolutions. Its first-order $H^2$
conclusion is unchanged. The new finite-sample theorem concerns fixed
physical windows. The affine implementation on unbounded domains
constructs windows using the same sample median and IQR, so the exact
conditional guarantee does not transfer automatically there. The endpoint
correction, grid choices and weight remain those of the previous rule.
Historical simulations request the binomial rule explicitly.

[All draws](../sim/quarter/budget_runs.csv) · [Paired gaps](../sim/quarter/budget_pairs.csv) ·
[Summary](../sim/quarter/budget_summary.csv). Each ratio is a geometric mean
of setting-specific mean ISE ratios with equal setting weights. The first
comparison uses our previous Bonferroni scan at .05. The second uses
the literal unadjusted $11/4$ scan. All methods use local refinement.

| Group | Settings | Budget / .05 | Budget / unadjusted |
|---|---:|---:|---:|
| Main audit | 72 | 1.00082 | 0.76845 |
| Extra normal mixtures and controls | 18 | 1.00800 | 0.90153 |
| Nonconstant cosines | 8 | 1.01356 | 1.02557 |
| Uniform | 1 | 0.9807 | 0.253 |

The main ratio's approximate 95% paired Monte Carlo interval is
[0.9997, 1.0019], conditional on the selected catalogue. In 26 of 72
settings the observed means tied to relative tolerance $10^{-10}$.
The new rule changed the resolution map on 6.71% of main draws and
refined 3.65% of base cells versus 4.14% for the .05 scan. It is slightly
more conservative. On uniform data at $n=3125$ the exact expected numbers
of flags are 26.347 unadjusted, 0.03464 for .05, and 0.01853 for the
budget rule. These expectations sum marginal probabilities, without
treating the windows as independent.

Reproduce after [the original risk replay](../sim/quarter_risk_run.R).
The runner checks every old binomial loss directly before reporting.

~~~sh
Rscript --vanilla sim/quarter_budget_check.R
Rscript --vanilla sim/quarter_budget_run.R
Rscript --vanilla sim/quarter_budget_report.R
~~~
