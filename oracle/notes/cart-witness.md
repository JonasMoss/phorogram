# Separating the competing CART peak from the winning location

*Research proposal and paired mesh experiments. The uniform [contact test](cart-gate.md) still requires an expectation of at least 3.001 at every admissible starting state.*

## 1. Two marginal calculations suffice for a lower bound

Consider the [signed tree with early stopping](cart-walls.md). At a nonforced node of length $\ell$ let $b=\ell^3/12$, $\tau=\sqrt b/4$ and $m,v$ be the maxima of the signed contrast and its negative. At a positive signed winner let $G$ be the bias gain, $S=\sqrt G$, $z=m-S$ and $A=\ell^{3/2}/4$. The middle-half rule gives $\sqrt{3/4}A\le S\le A$.

Use the following local payment floor $F$ and ideal payment $I$.

| Condition | $F$ | $I$ |
|---|---:|---:|
| $m\le0$ | $9b/16$ | $b$ |
| $0<m\le\tau$ | $0$ | $G$ |
| $m>\tau$ | $\min(G,z^2)$ | $G$ |

For $E=\{v>\max(m,\tau)\}$, the local two-test payment $q$ satisfies
$$
 q\ \ge\ F+(I-F)1_E.
$$
Indeed a crossing earns $I$. Without a crossing the first two rows are immediate, and in the last row a strict positive win earns $F$. The mesh code sets $F=0$ on an exact tie $v=m>\tau$ to match its convention for $q$. To use the displayed floor for that convention in a continuum integration, exclude ties of positive mass or account for them separately. The inequality can be strict for a small positive winner.

Let $E_N\subseteq E$ be any sufficient test. Choose a nonnegative price $\lambda$ depending only on the incoming state and $m$. Then
$$
 q\ \ge\ \underbrace{\min(F,I-\lambda)}_{\text{depends on the signed winner}}
       +\underbrace{\lambda 1_{E_N}}_{\text{no location needed}}. \tag{1}
$$
When $E_N$ holds the right side is at most $I$, and otherwise at most $F$. The first term can be negative. Clipping it to zero while retaining the second term can invalidate the inequality.

This separates the integration. The first term uses only the signed winner's height and location under the incoming upper constraints. The second uses only the probability of a crossing in a height band. The decision to descend still depends on $m>0$ alone, so neither child inherits a lower constraint. Child expectations can be integrated separately under the signed winner law. This argument makes no independence assumption between the two peaks.

**Pricing a height band.** Fix the band and let $B=I-F$. For constant $\lambda$ the conditional mean on the right of (1) is
$$
 E F-E(\lambda-B)_+ +\lambda \Pr(E_N).
$$
It is maximized at a $\Pr(E_N)$-quantile of $B$, by the left and right slopes. Thus one can compare several constant prices using only the two marginal bounds, taking their maximum after integration on the band. The option $\lambda=0$ always recovers the floor. This also gives a check on how much further refinement can help without joint information.

## 2. Finite witnesses on a continuous path

Below length 6 take the $N/2+1$ sites $j\ell/N$ in the closed middle half. Write $v_N$ for the largest negative contrast there. For $m\le\tau$ use $y=\tau$. Otherwise use $y=\lceil40m\rceil/40$. Require $v_N>y$. This implies $E$ even when the signed winner ranges over the entire continuum. At larger lengths omit this correction.

On a band $a<m\le c$ with constant $y$, let $T(u)$ be incoming contact mass with signed maximum at most $u$. Let $T_N(u,y)$ impose also $v_N\le y$. The unnormalized mass of a witness in the band is exactly
$$
 T(c)-T(a)-T_N(c,y)+T_N(a,y).
$$
For the first band extending to $-\infty$ the two $a$ terms vanish. A lower bound uses directed endpoints in order lower, upper, upper, lower. The two $T_N$ integrals can use one-sided upper passage kernels with lower truncations of the ordinates at the witness knots. Insert those knots explicitly and split integration panels at the lower cutoffs. The [existing error proof](cart-contact-sign.md#4-error-of-integration) needs to be checked for the new durations, cutoffs and envelope ranges. The calculation has no location restriction on the crossing event.

## 3. How much score survives?

The [paired pilot](../sim/cart/gate/witness.csv) uses the same signed choices, three-wall discards, forced tips through length 0.67 and eight-cut horizon as [the wall comparison](cart-walls.md). The grid columns use $F+(I-F)1_{E_N}$. The separate columns use (1) **and** limit each branch to two more cuts starting at the first node of length at most 2.25, counting that node. Forced tips after the second cut still pay. All columns are means over 2,048 paths normalized by $L/s$ for starting length $s$.

| Length | State | Knots and space per unit | Path mesh per unit | Three walls | Grid 128 | Grid 512 | Separate 128 | Separate 512 |
|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
| 33 | 9 | 4, 16 | 256 | 3.1178 | 3.0606 | 3.0971 | 3.0348 | 3.0713 |
| 33 | 9 | 4, 16 | 1024 | 3.1791 | 3.1092 | 3.1453 | 3.0845 | 3.1202 |
| 33 | 9 | 8, 32 | 1024 | 3.1804 | 3.1109 | 3.1478 | 3.0870 | 3.1232 |
| 33 | 9 | 8, 32 | 4096 | 3.1699 | 3.0920 | 3.1256 | 3.0668 | 3.1001 |
| 33 | 12 | 4, 16 | 256 | 3.1395 | 3.0792 | 3.1175 | 3.0546 | 3.0921 |
| 48 | 3 | 4, 16 | 256 | 3.1384 | 3.0785 | 3.1144 | 3.0538 | 3.0894 |
| 48 | 9 | 4, 16 | 256 | 3.1680 | 3.1086 | 3.1447 | 3.0831 | 3.1188 |
| 96 | 4 | 4, 16 | 256 | 3.3259 | 3.2594 | 3.3000 | 3.2362 | 3.2764 |
| 96 | 10 | 4, 16 | 256 | 3.2039 | 3.1395 | 3.1797 | 3.1160 | 3.1558 |

For the heuristic price below length 6 use $\lambda=I-F$ on a nonpositive maximum. For a positive maximum put
$$
 S_0^2=A^2(1-\tfrac14\min(1,\max(0,2m-1.5))).
$$
Use $\lambda=S_0^2$ for $m\le\tau$ and $\lambda=(2mS_0-m^2)_+$ otherwise. This evaluates the bonus at a reference signal determined by height alone. At lengths at least 6 set $\lambda=0$.

The original length-33 state-9 row gives only 1.7061 from the floor alone and 2.0687 from paying $I$ only on an exact mesh crossing, both including tips. Keeping all tests and shortening the horizon alone costs $0.00521$ with paired standard error $0.00013$. Using the 128 grid alone costs $0.05723$ with paired standard error $0.00285$. The absolute loss of that grid rises to $0.07789$ on the finest path mesh. A fixed witness grid can miss more crossings as the path mesh improves.

**Where the extra score comes from.** Sum $q-F$ on nodes with $2\le\ell<5$ and divide its sample mean by the difference between the three-wall and floor means. This share ranges from 79.29% to 81.17% across the nine rows. On the original length-33 state-9 run these nodes contribute 1.1193 of the 1.4117 above the floor.

The price and cutoffs were explored on the same pilot data. Each test site is rounded to the nearest path site and omitted if that leaves the search. The signed winner, the floor and the price still use the full path mesh. No rounding allowance for integrating location or height has been charged. The smallest separate-512 mean has standard error 0.0126. The runs measure neither continuum discretization error nor performance on unvisited histories.

## 4. Next calculations

1. **First integration test.** Export inherited walls at lengths 2 to 5, including examples with an uncovered part of the search. Compare the cost of bounding the signed winner term with that of the two additional knot-truncated integrals. Use signed lower and upper masses for the first term where it can become negative. Check the loss from height and location subdivision before attempting a large table. The [first-exception argument](cart-subtree.md) can handle some tightly constrained smaller states if enough cuts remain.
2. **Pay for errors where they occur.** In a finite partition of states including remaining depth, normalize values by $L/\ell$. For a proposed value $V_i$, suppose the one-step lower estimate plus expected child values, weighted by child length fractions, is at least $V_i-\delta_i$ throughout cell $i$. Follow a uniform spatial tag until stopping or discard. Telescoping gives at least $V_{\rm start}-\sum_i\bar\mu_i\delta_i$ for nonnegative errors, where $\bar\mu_i$ bounds the expected visits of that tag to $i$. To certify these weights one needs upper transition masses for moving incoming walls. Pilot visit counts alone cannot supply them.
3. **Control variation at large nodes.** Let $J$ be the integral of the noise bridge above its chord and $T(U)$ the passage mass under the incoming ceiling. For an ordinary bridge conditioned under $U$, Gaussian tilting gives
$$
 R_U(\theta)=E_U e^{\theta J-\theta^2 b/2}
 =T(U-\theta x(\ell-x)/2)/T(U).
$$
At a signed winning pin, $J=\sqrt G z+J_L+J_R$ and $b=G+b_L+b_R$. Given the child product law, the conditional mean of $e^{\theta\sqrt G z-\theta^2 G/2}R_L(\theta)R_R(\theta)$ equals $R_U(\theta)$ after averaging over the pin, exposing both children even at a stop. Subtracting $R_U$ gives an exact zero-mean correction under those hypotheses. The second derivative includes the conditional area variances. Check the contact limit and test whether these corrections improve a one-sided bound on inherited walls.

A separate statistical option is to reuse the [archived products](cart-peaks.md#5-outcome) at the original fixed stake. Under the same sampling and enclosure hypotheses, a witnessing length with $B(R)\le b_0$ implies conditional mean at most $c=1+0.03(b_0+0.000048-3.081)$ for its next product factor. Hence $Q_i(n)/c^n$ is a nonnegative supermartingale in its batch. If every slab clears a normalized threshold, the fixed witnessing slab clears it too, so Ville's inequality applies without summing over slabs or looks. For example, at $b_0=3.0406$ the archived minimum product floor gives $(3121217/3125000)^{16384}/24477464<10^{-16}$. This is a retrospective sensitivity calculation for a fixed rule. The [prespecified decision](cart-peaks.md) remains as reported. Reweighting cannot test the sampling assumptions or establish a deterministic inequality.
