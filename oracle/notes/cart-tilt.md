# How often does a Gaussian winner change under a tilt?

*Paper proof awaiting review. Used for [the last CART alignment](cart-align.md).*

On a compact interval $I$, consider the maximizer $X_t$ of
$$
 m(x)+N(x)+tx,\qquad x\in I,
$$
with $N$ a continuous centered Gaussian process. Use the **same sample** at both tilts. The main observation is that a change in the winning location can be bounded by the expected noise at the winner. A lower bound on increment variance is essential for this argument.

## 1. Statement

Suppose $m$ is twice differentiable with $m''\le-\kappa<0$ and
$$
 c|x-y|\le E(N(x)-N(y))^2\le V|x-y|,\qquad c>0.
$$
Suppose also that the maximum is almost surely unique at each fixed endpoint tilt $a,b$. For any $q>0$,
$$
 \Pr(X_a\ne X_b)\ \le\
 \frac{4|b-a|}{3c}\left(\frac{2q^2}{\kappa}+\frac{3V}{4q}\right). \tag{1}
$$
In particular $\kappa=0.46$, $c=0.79$, $V=1.03$ and $q=0.45$ give a bound of $4.4|b-a|$. There is no factor growing with the length of the search window.

## 2. A finite Gaussian identity

Fix distinct sites $x_i$ and put $N_i=N(x_i)$, $C_{ij}=E N_i N_j$ and $D_{ij}=C_{ii}+C_{jj}-2C_{ij}$. Use softmax probabilities
$$
 p_i(t)=\frac{\exp(\lambda(m(x_i)+N_i+t x_i))}
 {\sum_j\exp(\lambda(m(x_j)+N_j+t x_j))},\qquad \lambda>0 .
$$
Differentiate on this single sample. Since $p_i'=\lambda p_i(x_i-\sum_jp_jx_j)$,
$$
 \frac12\sum_i|p_i'|\le
 \frac\lambda2\sum_{ij}p_i p_j |x_i-x_j|
 \le\frac{\lambda}{2c}\sum_{ij}p_i p_j D_{ij}.
$$
By Gaussian integration by parts,
$$
 E\sum_i p_i N_i
 =\lambda E\sum_i p_i(C_{ii}-\sum_jp_j C_{ij})
 =\frac\lambda2 E\sum_{ij}p_i p_j D_{ij}. \tag{2}
$$
Indeed write the finite vector as a linear image of independent standard normals and use $\partial p_i/\partial N_j=\lambda p_i(1_{i=j}-p_j)$. The derivatives are bounded for fixed $\lambda$. Singular covariance is allowed.

Integrate the derivative bound from $a$ to $b$, assuming $a<b$. The left bounds the expected total variation distance between the **two random probability vectors on the same path**. At each fixed tilt the finite maximum is unique almost surely by the variance lower bound. As $\lambda\to\infty$ the distance tends to the indicator of different winners. On the right use (2) first, then dominated convergence with $\max_i|N_i|$ as dominator. Hence for the finite winners
$$
 \Pr(X_a\ne X_b)\le \frac1c\int_a^b E N(X_t)\,dt . \tag{3}
$$
Taking the distance after averaging the vectors would lose the pathwise comparison.

## 3. Bounding the noise at the winner

For each $t$ let $x_*$ be the deterministic maximizer of $m(x)+tx$ on the interval. On a grid of mesh at most $\delta$ containing both endpoints, choose a nearest site $x_0$. Write $\epsilon$ for the loss in deterministic value at $x_0$ relative to $x_*$. This tends to zero uniformly for $t$ between the two tilts by uniform continuity. Strong concavity including a possible boundary maximum gives
$$
 \kappa |X_t-x_*|^2/2\le N(X_t)-N(x_0)+\epsilon.
$$
Subtract one quarter of this quadratic cost from the noise. After taking expectations and using $E N(x_0)=0$ we obtain
$$
 \tfrac34 E N(X_t)
 \le E\max_i \{N_i-\kappa|x_i-x_*|^2/8\}+\epsilon/4.
$$

The expectation on the right increases weakly on replacing $N_i$ by $\sqrt V W(x_i-x_*)$ for a standard two-sided Brownian motion $W$ (Sudakov–Fernique with a deterministic offset). To see this directly, interpolate between independent vectors as $\sqrt{1-s}\,N+\sqrt s\,\widetilde N$. Replace the maximum including its offsets by log-sum-exp divided by $\lambda$. Differentiating the expectation and using the same integration by parts gives $\lambda E\sum_{ij} p_i p_j(\widetilde D_{ij}-D_{ij})/4\ge0$ on $0<s<1$, with weights at the interpolated vector. Use continuity at the endpoints and send $\lambda$ to infinity.

Now $\kappa z^2/8\ge q|z|-2q^2/\kappa$. On each independent half-line the supremum of $\sqrt V W(z)-q|z|$ has exponential tail $\exp(-2qx/V)$ for $x\ge0$. This follows by stopping the exponential martingale at the first hit of $x$ or time $n$, then sending $n$ to infinity using bounded convergence for the stopped martingale. The maximum of the two independent suprema has mean $3V/(4q)$. This proves the desired bound in (3) up to $\epsilon$.

Finally refine the grid. By continuity, compactness and uniqueness at the two fixed tilts the finite winners converge almost surely to their respective continuum winners. If these differ then the finite winners eventually differ. Fatou's lemma proves (1). There is no need for uniqueness simultaneously at every tilt.

## 4. Scope

[CartTilt.lean](../lean/HaarRisk/CartTilt.lean) checks the finite sum inequalities, covariance identity, concavity and numerical estimates used here. Differentiation, Gaussian integration by parts, the Brownian supremum and the probability limits are paper arguments. This proof is independent of the [lattice tie count](cart-jumps.md) and the [random height envelope](cart-window.md).
