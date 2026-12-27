# Can AIC choose the number of bins after fitting the cuts?

The original MSc idea was to estimate the optimism of an irregular histogram
from the cube-root limit of its fitted cuts. The limiting experiment predicts
a correction of **four times the expected excess risk** at fixed bin count.
The question for model selection is how that correction changes when the
number of bins grows. Start with a minimum width of order $n^{-1/3}$, where
estimating heights and searching for cuts can cost the same order.

**Conjecture.** Research questions and proposed limits below are unverified.
**Paper.** The algebra and the conditional scaling argument below have had
no AI referee. No human has read this note. The literature check is open.

## Which risk?

Take iid observations on $[0,1]$ with density $f$, law $P$ and empirical law
$P_n$. For each feasible count $k$ fit a histogram $\hat g_k$ with widths
at least $w>0$ and heights $N_I/(n|I|)$. Minimise one of these contrasts,
in units per observation, using a measurable tie rule or a measurable fit
within $o(n^{-1})$ of the infimum.

| Fit | Training contrast $R_n(g)$ | Loss $R(g)-R(f)$, replacing $P_n$ by $P$ |
|---|---|---|
| Least squares | $\int g^2-2P_ng$ | $\int(g-f)^2$ |
| Likelihood | $-P_n\log g$ | $\mathrm{KL}(f\Vert g)$ |

The [price convention](../entries/width-and-price.md) multiplies likelihood
by two. For expected forward KL a positive-mass empty bin can give infinite
risk even if emptiness is very rare. One option is to fit raw and score
$(1-1/n)\hat g_k+1/n$ on **both** training and test data. Check the
smoothing error before carrying over any raw-fit expansion.

Write $L_k=R(\hat g_k)-R(f)$ with the scoring convention fixed. AIC tries
to estimate expected test contrast for each candidate. The best count
chosen before sampling has risk $\min_k E L_k$. The stronger hindsight
benchmark is $E\min_k L_k$. It sees the truth only after the list of fits
has been made. The [partition oracle](../entries/oracle-loss.md) can also
move the cuts using the truth. Even an unbiased estimate at each count
does not guarantee good selection over that list.

## The original fixed-count calculation

**Paper.** The [fixed-bin notes](../note/fixed-bin/README.md) give the
[split and height limit](../note/fixed-bin/histogram-curvature.pdf) on
page 4 for a vanishing width floor. The joint risk and training improvement
calculation below still needs a moment argument to justify the proposed
correction in expectation.

**Paper.** For deterministic population optimum $g^*_k$ put
$$
 A=R(\hat g_k)-R(g^*_k),\qquad B=R_n(g^*_k)-R_n(\hat g_k).
$$
As long as expectations exist, $E[R(\hat g_k)-R_n(\hat g_k)]=E(A+B)$
by unbiasedness at $g^*_k$. With deterministic cuts the exact least-squares
optimism is $2\sum_I p_I(1-p_I)/(n|I|)$, by the binomial variances, where
$p_I=P(I)$. Substituting selected cuts into that formula misses the search.

**Conjecture.** Fix $k\ge2$ and a positive width floor. Start with a positive
smooth density, a unique interior population optimum with slack widths,
distinct adjacent heights $c_j$ and positive definite Hessian $H$ of the
population contrast after optimising heights. A cut displacement $r$ costs
order $r^2$ and changes empirical noise by order $\sqrt{|r|/n}$.
At $t=t^*+n^{-1/3}u$ the proposed local training contrast increment,
multiplied by $n^{2/3}$, is
$$
 Q(u)-W_\sigma(u),\qquad Q(u)=u^\top Hu/2,\qquad
 W_\sigma(u)=\sum_{j=1}^{k-1}\sigma_j W_j(u_j).
$$
Use independent two-sided Brownian motions. The noise coefficient is
$\sqrt{f(t_j^*)}$ times $2|c_{j+1}-c_j|$ for least squares or
$|\log(c_{j+1}/c_j)|$ for likelihood. These are the jumps of the sample
integrand. For $Z=\arg\max(W_\sigma-Q)$ the joint target is
$$
 n^{1/3}(\hat t-t^*,\hat c-c)\Rightarrow (Z,Dc(t^*)Z),\qquad
 n^{2/3}(A,B)\Rightarrow (Q(Z),W_\sigma(Z)-Q(Z)).
$$
Here $c_j(t)=P([t_{j-1},t_j])/ (t_j-t_{j-1})$. At fixed cuts the
height error is root-$n$, giving a smaller quadratic contribution at fixed
$k$. Prove localisation, joint convergence and uniform integrability of
the scaled risk terms separately. Weak convergence alone cannot price a fit.

**Paper.** Assume these limits and moment conditions, and a measurable
maximiser with integrable quadratic cost and finite expected supremum.
For $a>0$ Brownian scaling under $u=a^{-2/3}v$ gives
$$
 C(a)=E\sup_u\{W_\sigma(u)-aQ(u)\}=a^{-1/3}C(1).
$$
Testing $Z$ at every $a$ gives $C(a)\ge C(1)-(a-1)E Q(Z)$, so
$D_k=E Q(Z)=-C'(1)=C(1)/3$. Thus the expected training improvement
is three times the expected excess risk to first order. The proposed
criterion is
$$
 R_n(\hat g_k)+4n^{-2/3}\widehat D_k .
$$
For two bins $D_2=2^{1/3}\sigma^{4/3}H^{-1/3}E\xi^2$ with
$\xi=\arg\max_s\{W(s)-s^2\}$. This gives a check on simulation units.
The factor four concerns excess over $g_k^*$, excluding approximation
error. It says nothing yet about the accuracy of a plug-in $\widehat D_k$.

## Where the extrapolation can fail

**Paper.** For $f(x)=1+b(2x-1)$, $0<b<1$, least-squares projection error
is $b^2\sum_I |I|^3/3$ by integration. Equal widths minimise it.
With $u_0=u_k=0$, the fixed-count limit then has
$$
 Q(u)=\frac{b^2}{k}\sum_{j=1}^k(u_j-u_{j-1})^2,\qquad
 \sigma_j=\frac{4b}{k}\sqrt{f(j/k)}.
$$
The common $1/k$ cancels in the argmax. The dimension and the cost of
collective movements still change. Independent one-cut approximations
lose this dependence.

**Conjecture.** Adjacent heights differ by $2b/k$ while fixed-bin noise
is of order $\sqrt{k/n}$. This suggests studying $k^3/n$ together with
$kw\le1$. At $k\asymp n^{1/3}$, approximation error $k^{-2}$ and
fixed-cut estimation error $k/n$ both reach the cube-root risk scale.
Even perfect Gaussian coupling would leave the problem of overlapping
cut neighbourhoods. Adding the fixed-cut correction to the factor-four
term is a diagnostic, with no second-order justification yet.

## What the two width regimes tell us

* **Paper.** For $w\asymp n^{-1/3}$ the [rate argument](fixed-relative-width.md)
  gives order $n^{-2/3}$ in probability for the count oracle under its
  positive piecewise regular, nonflat assumptions. The sharp constant
  for prescribed counts remains the target. The [fixed-price theorem](../entries/width-and-price.md)
  concerns a different optimisation. In least squares its price even
  weights the bins by their heights.
* **Paper.** The [Brownian count oracle](least-squares-count.md) pays a
  logarithmic price as the local minimum width vanishes. An AI referee
  checked that argument. Choosing the count alone cannot undo the search
  for unusually noisy short bins.
* **Conjecture.** For $w=n^{-\beta}$, $1/3<\beta<1$, the sample drafts
  [Fit then count](fit-then-count.md) and [One count curve](unified-fit-loss.md)
  propose sharp realised loss curves on scale $(\Lambda/n)^{2/3}$ at counts
  of order $(n/\Lambda)^{1/3}$, $\Lambda=2\log(n^{-1/3}/w)$.
  Their sample estimates need verification and mean convergence needs
  tail bounds. The proposed homogeneous curve has a cusp at its minimum.

## First problem for the next investigation

**Conjecture.** Observe $dY=x\,dx+dW$ on $[0,T]$. Fix $\delta>0$ and
$0<z<1/\delta$. Among partitions with lengths at least $\delta$ and
exactly $\lfloor zT\rfloor$ bins maximise $\sum_I Y(I)^2/|I|$, using
increments on each interval. For the selected partition $\pi$ seek
$$
 \mathcal R_\delta(z)=\lim_{T\to\infty} E\,T^{-1}
 \sum_{I\in\pi}\left(\frac{|I|^3}{12}+\frac{W(I)^2}{|I|}\right).
$$
The two terms follow by orthogonality on each interval, even after
selection. For the same fit $g$ record the training contrast relative to
the truth, $\int(g-x)^2-2\int(g-x)\,dW$. Interpret $\int g\,dW$ as
the selected finite sum of heights times increments. The partition sees
the whole path. Subtracting training from true loss gives the optimism
directly, without estimating a Chernoff constant.

1. Establish a constrained limit for the training score. Try concatenating
   long blocks and correcting the count at negligible cost. Check equality
   with the scalar-price dual, allowing either sign of the price. See
   [Which count oracle?](fixed-relative-width.md#which-count-oracle).
2. Add a small multiple of true loss to the objective. Control both
   one-sided derivatives of the limiting optimum at zero to recover risk.
   Seek uniform concentration across counts and control near the endpoints
   before interchanging expectation, minimum and limit.
3. Transfer to samples with $n^{1/3}w\to c>0$. Allocate the **ordinary**
   count across regions of differing slopes and noise. Test whether the
   corrected criterion and realised loss agree uniformly up to a random
   term common to all counts. Compare the two count oracles.
4. Check both boundaries of the theory. At small $\delta$ compare with
   the proposed logarithmic curve at its rescaled counts. At small $z$
   ask whether the factor four returns after subtracting projection error.
   The long-window and fixed-count limits may fail to commute.

For a first numerical check use the linear density above with known $H$
and $\sigma$. Record $A$, $B$ and their sum on the same samples, varying
$n,k,w$ independently within feasibility. Compare $E B/E A$ with three
before estimating any nuisance parameters. This separates finite-sample
error in the limiting experiment from error in the plug-in penalty.

## Earlier work

The relevant starting points are Akaike's information criterion, Kim and
Pollard's *Cube Root Asymptotics* (1990), and Banerjee and McKeague's
*Confidence sets for split points in decision trees* (2007) for regression
stumps. The [search degrees of freedom note](search-df.md) gives a
deletion-based comparison for a different, piecewise affine estimator.
