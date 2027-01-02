# A CART test starting exactly at the two contacts

*Paper reduction in the Brownian model. The conditional expectation inequality is open.*

The [terminal interval test](cart-gate.md) can dispense with the strip widths and pin values. There is also a free interval between the two inherited walls and a constraint on the slope at the last cut. These facts give a smaller test with no limiting parameters in its statement. In particular we can ask for a lower bound using only **eight cuts**.

## 1. State and score

Keep the modified coarse tree, the discard for large windows, and the exterior parameter bounds $|z|\le20$, $|\beta|\le3$ of [the reduction](cart-gate.md#3-which-ancestors-can-still-constrain-the-path). Drop the pin tests altogether. On each retained terminal of length $32<s\le96$ there is a last cut, with data specified at its endpoint in inward coordinates,
$$
 -16\le d\le16,\qquad l=2(s+d)>96,\qquad
 r_t=\sqrt{l/4-(d+t)^2/l},\qquad \beta=z r_0/s .
$$
Indeed if $m$ is the parent noise slope, the noise at the cut is the noise at the far end of the child minus $ms$ plus $r_0 z$. Thus the difference of slopes is fixed. At the opposite end take either no wall, or another ancestor with
$$
 -16\le d'\le16,\qquad 2(l+d')\le l'\le96\cdot2^{24},\qquad
 |z'|\le20,\quad|\beta'|\le3 .
$$
Its child of length $l'/2-d'$ contains the last parent. If these were consecutive ancestors, equality holds in the length lower bound and $\beta'=z'r'_0/l-\beta$, with $r'_0$ computed from the older cut. The minus sign is due to the reversal of direction. We allow the larger set without this latter relation. An endpoint at the root boundary has no wall. A large-scale ancestor window missing the terminal supplies no wall.

Use the inward upper walls
$$
 U(t)=\beta t+(t^2+2dt)\frac{r_t/2-z/l}{r_t+r_0},
        \qquad 0\le t\le \rho=16-d
$$
and the primed version at the opposite end. A missing or zero-length wall has reach zero. The reach of the last wall is strictly less than $s-32$, since $l>96$. Hence **the two reaches add to less than $s$**, even when the other reach is 32. The unconstrained middle has positive length for every fixed state.

The terminal chord is zero. Keep the [budget score](cart-gate.md#1-a-lower-bound-that-can-be-averaged-along-one-branch) and let $H_D$ pay for at most $D$ cuts on a branch. At depth $D$ pay the forced stopping amount if the node has length at most $0.67$, otherwise pay zero. Then
$$
                    0\le H_D\le H\le2800,\qquad H_{18}=H .
$$
These are spatial means. The choice $D=8$ is motivated by [mesh diagnostics](../sim/cart/gate/README.md). It is legitimate at any depth to change the remaining payment to zero. There is no claim that all paths finish in eight cuts.

## 2. An ordinary integral for the contact law

Fix a collar width $h<0.16$, positive and smaller than each positive reach. All CART evaluations above the cutoff are in $[h,s-h]$ or at the two known terminal endpoints. Use $y$ for the value at the inner end of a collar and $\phi_t$ for the centered normal density of variance $t$.

At an end without a wall let $f(y)=\phi_h(y)$. At an end with a wall, put $b=U(h)-y$ and $f(y)=0$ for $b\le0$. Otherwise put
$$
 f(y)=\frac{2b}h\phi_h(b)
 \exp\left(U'(h)b-\frac12\int_0^h U'(t)^2\,dt\right)
 E\exp\left(-\int_0^h U''(t)Q_t\,dt\right). \tag{1}
$$
Here $Q$ is the norm of three independent Brownian bridge coordinates running from zero to $(b,0,0)$ in time $h$. Denote the two functions in left-to-right order by $f_l,f_r$.

For any bounded measurable score $F$ evaluated on the interior and the known endpoints define
$$
 T(F)=\int_{\mathbb R^2} f_l(y) f_r(w)\phi_{s-2h}(w-y)
      E_{y,w}[F\,1_A]\,dy\,dw. \tag{2}
$$
The expectation uses an ordinary bridge on $[h,s-h]$ from $y$ to $w$. Event $A$ imposes the remaining portions of the two walls there. Use the original leftmost rule at ties. The wall contacts outside this interior have already been accounted for in (1). The denominator $T(1)$ is finite and positive. For positivity take both collar values sufficiently low and use the full support of a bridge about a line strictly below both walls. The required integrability follows below.

A sufficient test for $LC(R)>3.0005$ for every $R>96$ is, for each state in Section 1,
$$
                           T(H_D-3.001)\ge0. \tag{3}
$$
For a bound on $H$ it suffices to verify (3) at any one depth per state, since $H_D\le H$ pointwise. The test may equally well use $H$ everywhere. With $D=8$, a tagged calculation of the score only needs eight cut positions and eight standardized noises, in addition to the turns. The bridge passage probabilities and the parameter coverage still require rigorous bounds.

## 3. Deriving the entrance weight

Fix the state. Approach the contact from inward time $\eta\downarrow0$ with ordinate $p\to0$ and positive gap $a=U(\eta)-p$. No relative rate between $a$ and $\eta$ is required. The transition density to $y$ in time $q=h-\eta$ with survival below the wall is
$$
 \begin{split}
 K_{\eta,p}(y)={}&\phi_q(b-a)(1-e^{-2ab/q})\\
 &{}\cdot\exp\left(U'(h)b-U'(\eta)a-\frac12\int_\eta^h U'(t)^2\,dt\right)
 E\exp\left(-\int_\eta^h U''(t)Q_t^{a,b}\,dt\right), \tag{4}
 \end{split}
$$
for $b>0$, and zero otherwise. To see this, the gap is Brownian motion with deterministic drift $U'$. Change measure from zero drift by the exponential of the integral of $U'$ against the gap increments minus half its squared norm. Integration by parts gives the displayed exponent. Reflection gives the killed density on the first line. A path hitting a smooth wall strictly before the end has probability zero of subsequently staying on one side, by absolute continuity and reflection. The endpoint has a density. Thus either tie convention gives the same transition density.

Under the undrifted killed bridge the gap $Q^{a,b}$ has the law of a three-dimensional Bessel bridge. In fact the radial transition density from $a>0$ to $b>0$ is
$$
 (b/a)(\phi_q(b-a)-\phi_q(b+a)),
$$
by integrating the three-dimensional Gaussian over the sphere. The factors $b/a$ telescope and cancel when bridging. Equivalently, start at $(a,0,0)$, take a terminal direction on the sphere of radius $b$ with density proportional to $\exp((ab/q)\cos\theta)$ relative to uniform area, and take the norm of the vector bridge.

After linear time rescaling to the unit interval, this description uses a straight segment plus $\sqrt q$ times a standard vector bridge. For fixed $b$, as $(\eta,a)\to(0,0)$ the direction density converges uniformly to one. Rotational invariance allows a fixed terminal direction at starting radius zero. For a standard three-dimensional unit bridge $\mathcal B$ this gives
$$
             \sup Q^{a,b}\le a+b+\sqrt h\sup_{[0,1]}\|\mathcal B\| .
$$
The supremum has all exponential moments by Gaussian tails for the three coordinate suprema. The wall is smooth on the collar. Dominated convergence and $(1-e^{-2ab/q})/a\to 2b/h$ give $K_{\eta,p}/a\to f$ pointwise. For $q\ge h/2$, $a\le1$, the same bounds and $1-e^{-v}\le v$ give an integrable envelope
$$
            C b\exp(-b^2/(4h)+Cb)\,1_{\{b>0\}}
$$
with state-dependent $C$. This also proves $L^1$ convergence. Without a wall the free density converges in $L^1$ to $\phi_h$ with no division.

For a pinned core with both strips shrinking, condition on passing its omitted tests. Split its bridge at the two collar ends. Before normalization the factors in (2) are the two densities (4) or their free versions and the middle bridge term, divided by the free transition density across the core. Common factors, including the two initial gaps when present, cancel in the ratio. The middle transition density is bounded. The product of the rescaled endpoint densities converges in $L^1$ by the preceding argument. Hence the conditional law on the **whole interior** converges in total variation and its mean of $F$ tends to $T(F)/T(1)$. There is no continuity assumption on the CART maximizer as a function of the path. The limit for our score is independent of $h$ since the same shrinking-core means work for any such collar.

## 4. Why a pointwise limit suffices

Apply the following argument to the full score ($D=18$) or any fixed depth. At mesh $\delta_n=2^{-20-n}$ use the [exterior reconstruction](cart-gate.md#3-which-ancestors-can-still-constrain-the-path) for each possible core. Retention does not test the two pin values. Let $M_n$ be the conditional mean of $H_D$ given the exterior and passage of the omitted tests. Set it to zero for a zero passage probability. For the contribution of any one candidate, the exterior-conditional means of
$$
              \frac{s}{R}1_{\rm accepted}H_D,\qquad
              \frac{s}{R}1_{\rm accepted}M_n
$$
are identical. Sum over the finitely many possible cores and take expectations. The resulting identity is
$$
 E\sum_{I\ {\rm retained}}\frac{|I|}{R}H_D(I)
   = E\sum_{I\ {\rm retained}}\frac{|I|}{R}M_n(I). \tag{5}
$$
On the right the sum now runs over the **actual terminals of the modified tree**. These are the same finite collection for every $n$ on a fixed realization. The law used to compute $M_n$ depends only on each such interval, its endpoint walls and the shrinking strips with their pins.

Almost surely none of the accepted candidates at any mesh has zero conditional passage probability, by the countable union of conditional null events. In particular any pin in an active smooth wall has strictly positive gap, since a bridge starting on the wall has zero survival. By continuity the realized pins tend to zero after chord subtraction. Apply Section 3 separately to each realized terminal. The spatial sum on the right is bounded by 2800, so dominated convergence in (5) replaces $M_n$ by $T(H_D)/T(1)$ in expectation. This argument never divides an error bound by a minimum passage probability over all states.

By (3) the resulting mean is at least 3.001 times the expected retained fraction. The [final comparison](cart-gate.md#4-the-remaining-test) applies unchanged. Dropping the pin tests only improves the mass estimate. The price and horizon bounds hold pathwise and the only discarded intervals are those specified in Section 1.

[CartGate.lean](../lean/HaarRisk/CartGate.lean) proves the prefix bound, the last slope and free middle identities, the finite conditional replacement and the bounded convergence implication under their inputs. The entrance law, exterior decomposition and application to random CART trees are on paper. **Inequality (3) remains open.**
