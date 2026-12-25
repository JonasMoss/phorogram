# CART against greedy splitting with a window that is not small

*Part of [Why CART fails and greedy splitting works](cart.md), which has the results in short.*

*By an AI agent, not refereed. Two propositions with proofs on paper; the comparison between them is computer-assisted (ordinary double precision, sums rounded in the safe direction, no interval arithmetic). Nothing is in Lean.*

[window-cuts.md](window-cuts.md) treats windows $\varepsilon\to0$. Here $\varepsilon$ is fixed and explicit. **The result is partial: it covers bins of moderate length and windows up to about $\frac1{24}$. It does not cover the middle half, and it does not cover long intervals.** The last section says what is lost where.

## The result

**Model** as in [window-cuts.md](window-cuts.md): $S(x)=\frac{x^2}2+W(x)$ on $[0,l]$, and cuts at fractions $p$ with $|p-\frac12|\le\varepsilon$. A cut of a bin of length $r$ changes the cost by $Z_p^2-a_p$, with $a_p=\frac{r^3p(1-p)}4$ and $Z_p=\frac{R_p}{\sqrt{rp(1-p)}}$, where $R$ is $W$ minus its chord.

* $D_\varepsilon(l)$: mean cost if each bin is cut at the largest $(\sqrt{a_p}-Z_p)^2$ and the tree is then pruned in the *best* way, with $f$ and $W$ known.
* $G_\varepsilon(l)$: mean cost if each bin is cut at the largest $a_p-Z_p^2$, and is final if that is not positive.

Both are without the noise $W(l)^2/l$ of the root, which is the same for both.

**Theorem (computer-assisted).** For all $\varepsilon\in[0.005,\frac1{24}]$ and all $l\in[2.4,3.5]$,
$$D_\varepsilon(l)>G_\varepsilon(l).$$
The difference is at least $0.0025$ there, and at least $0.022$ for $\varepsilon\in[\frac1{128},\frac1{32}]$, $l\in[2.8,3.5]$.

These hold for whole ranges of $\varepsilon$ and $l$, not only at grid points. Some cells of the [table](../sim/window_fixed/separate.csv):

| $\varepsilon$ in | $l$ in | $D_\varepsilon\ge$ | $G_\varepsilon\le$ | separated for $l$ in |
|:--|:--|--:|--:|:--|
| $[0.005,0.006]$ | $[3,3.05]$ | 1.149 | 1.135 | $[2.4,4.15]$ |
| $[\frac1{128},0.01]$ | $[3,3.05]$ | 1.145 | 1.117 | $[2.4,4.3]$ |
| $[\frac1{64},0.02]$ | $[3,3.05]$ | 1.133 | 1.085 | $[2.4,4.2]$ |
| $[0.025,\frac1{32}]$ | $[3,3.05]$ | 1.117 | 1.066 | $[2.4,3.9]$ |
| $[0.036,\frac1{24}]$ | $[3,3.05]$ | 1.100 | 1.058 | $[2.4,3.55]$ |
| $[0.055,\frac1{16}]$ | $[2.4,2.45]$ | 0.681 | 0.672 | $[2.4,2.6]$ |

Only $l\ge2.4$ was tried. The true gap is much larger: simulated at $\varepsilon=\frac1{32}$, $l=3$, the costs are about $1.26$ and $0.75$.

## Proposition 1: a lower bound for the data tree, for every $l$

The difficulty is that the cut is chosen by looking at $W$, so the two children are not fresh. The way out is to *reveal* all of $W$ in the window when a bin is cut. The choice depends only on that, so whatever is not revealed is still a Brownian bridge.

**State.** A bin of length $r$, with $W$ revealed at its ends and on shares $x$ and $y$ next to the left and right end. Given this, $W$ in between is a Brownian bridge.

**Lemma 1.** Let $d_1=\frac12-\varepsilon-x$, $d_2=\frac12-\varepsilon-y$ be positive, $s=2\sqrt{\frac{d_1d_2}{d_1+d_2}}$ and $\kappa=\frac{r^{3/2}}8\bigl(1-\sqrt{1-4\varepsilon^2}\bigr)$. For the cut $\hat p$ of the data tree, given everything revealed so far,
$$P(|Z_{\hat p}|\le\tau)\le P\Bigl(|N(0,1)|\le\frac{\tau+\kappa}s\Bigr).$$

*Proof.* Take the function that is $0$ on the revealed parts, constant on the window and linear in between, scaled to have $\int g'^2=1$. The bridge is $Ng$ plus an independent rest, with $N\sim N(0,1)$, and $g=\frac s2\sqrt r$ on the window. So $Z_p=\frac{s}{2\sqrt{p(1-p)}}N+m_p$, with slope at least $s$ in $N$ for every $p$. Fix the $m_p$. Then $\min_pZ_p$ is increasing in $N$ with slope at least $s$.

Let $|Z_{\hat p}|\le\tau$. Then $\min_pZ_p\le\tau$. Since $\hat p$ maximizes $|\sqrt{a_p}-Z_p|$, all $p$ have $\sqrt{a_p}-Z_p\le\frac{r^{3/2}}4+\tau$, so $Z_p\ge-\tau-2\kappa$. So $\min_pZ_p$ is in an interval of length $2(\tau+\kappa)$, and $N$ is in an interval of length $\frac{2(\tau+\kappa)}s$. The normal probability of such an interval is largest when it is centred at $0$. $\square$

In words: a random shift of the whole window cannot be undone by choosing the cut. The data tree could avoid noise only by leaving a cut that looks better.

**Proposition 1.** Let $F_{r,x,y}(t)$ be functions with $F_{r,x,y}(t)=1$ for $t\ge\frac{r^3}{12}$, and for smaller $t$
$$F_{r,x,y}(t)=E\,H\bigl(t-\zeta^2\bigr),\qquad \zeta=(s|N|-\kappa)^+,\qquad H(t)=\sup_{|u-\frac12|\le\varepsilon}\bigl(F_{ur,\,x/u,\,x'}*F_{(1-u)r,\,y',\,y/(1-u)}\bigr)(t),$$
where $x'=\frac{u-\min(\frac12-\varepsilon,1-y)}u$ and $y'=\frac{\max(\frac12+\varepsilon,x)-u}{1-u}$ are the newly revealed shares, $*$ is the convolution of the laws, $\zeta=0$ if $d_1\le0$ or $d_2\le0$, and $F=1$ on $t\ge0$ if the shares cover the bin or $r<0.4$. Then the best cost $K$ of the bin has $P(K\le t\mid\text{revealed})\le F_{r,x,y}(t)$. Hence $D_\varepsilon(l)\ge\int_0^\infty(1-F_{l,0,0})\,dt$.

*Proof.* $K=\min\bigl(\frac{r^3}{12},Z_{\hat p}^2+K_1+K_2\bigr)$. Reveal the window. Then $\hat p$ and $Z_{\hat p}$ are known, the children are independent given what is revealed, and their states are as stated. By induction $P(K_1+K_2\le t\mid\cdot)\le H(t)$. Average over the window: $H$ is increasing, and by Lemma 1 $Z_{\hat p}^2$ is stochastically at least $\zeta^2$. The induction starts at $r<0.4$, where the bound says only $K\ge0$. $\square$

**Rounding.** All of the following only lower the bound: larger shares (more is revealed, then average), smaller $r$ with $\kappa$ taken at the largest $r$, and costs rounded down. Revealing the window of a larger $\varepsilon_1$ is also allowed. So *the value computed for $\varepsilon_1$ is a lower bound for all $\varepsilon\le\varepsilon_1$*, and one computed at $l_0$ holds for all $l\in[l_0,l_{\max}]$. [Code](../sim/window_fixed/data.cpp).

Lower bounds for $D_\varepsilon(l)/l$, for **all** $\varepsilon\le\varepsilon_1$ ([file](../sim/window_fixed/lower.csv)):

| $\varepsilon_1$ | $l=4$ | $l=8$ | $l=16$ |
|:--|--:|--:|--:|
| $1/128$ | 0.460 | 0.575 | 0.609 |
| $1/64$ | 0.454 | 0.561 | 0.582 |
| $1/32$ | 0.439 | 0.518 | 0.489 |
| $1/16$ | 0.381 | 0.374 | |
| $1/8$ | 0.194 | 0.127 | |

The simulated values at $l=16$ are $0.667$, $0.675$ and $0.686$ for the first three windows. So for windows up to $\frac1{64}$ this bound is within about 14% there.

## Proposition 2: an upper bound for greedy

Let $w=\frac12-\varepsilon_1$, let $0<\varepsilon_0\le\varepsilon\le\varepsilon_1<\frac16$, and
$$h(a,s,\sigma)=E\bigl(a-(sN+\sigma)^2\bigr)^+.$$

**Lemma 2.** $h(a,s,0)-h(a,s,\sigma)\le c\,\sigma^2$ with $c=P\bigl(\chi^2_3\le a/s^2\bigr)$.

*Proof.* Let $\rho=\sqrt a$ and let $\varphi_s$ be the density of $sN$. Then $h$ is even in $\sigma$ and
$$-\tfrac12h''(\sigma)=q(\sigma)=P(|sN+\sigma|\le\rho)-\rho\bigl(\varphi_s(\rho-\sigma)+\varphi_s(\rho+\sigma)\bigr).$$
With $k=\rho\sigma/s^2$, for $\sigma>0$ the sign of $q'(\sigma)$ is that of $\frac{s^2}{s^2+\rho^2}-\frac{\tanh k}k$. As $\frac{\tanh k}k$ decreases from $1$ to $0$, $q$ first decreases and then increases to its limit $0$. So $q\le\max(q(0),0)=q(0)=c$. Integrate twice. $\square$

**Proposition 2.** For $l\in[l_0,l_1]$,
$$G_\varepsilon(l)\le A(l_1)-P_0\,h_0+2c\,e_1,$$

* $A(l)=E\min\bigl(\frac{l^3}{12},\ \frac{l^3}{12}-a_p+Z_p^2:\ p=\frac12,\frac12\pm\varepsilon_0\bigr)$, the cost after one cut at the best of three places,
* $P_0=P\bigl(Z_{1/2}^2<\frac{l_0^3}{16}\bigr)$,
* $h_0=\min_{|u-\frac12|\le\varepsilon_1}\bigl(\eta(u)+\eta(1-u)\bigr)$ with $\eta(u)=h\bigl(\frac{(ul_0)^3}{16},\sqrt{2-u/w},0\bigr)$,
* $c$ from Lemma 2 with $a=\frac{(ul_1)^3}{16}$, $s^2=2-\frac uw$ at $u=\frac12+\varepsilon_1$,
* $e_1=(\frac12+\varepsilon_1)\Bigl(\dfrac{\sqrt{3.68\,\varepsilon_1}}w+\dfrac{\varepsilon_1}{w(\frac12+\varepsilon_1)}\Bigr)^2$.

*Proof.* Every greedy cut lowers the cost, so stop after the children are cut once. The first cut costs at most $A(l)$ in the mean, and $A$ is increasing. The root is cut with probability at least $P_0$. A child of length $ul$ then gains at least $\bigl(\frac{(ul)^3}{16}-Z^2\bigr)^+$, with $Z$ the noise at the *middle* of the child.

Reveal $W$ at $0$ and $l$ and on the window of $\varepsilon_1$. The middle $\frac{ul}2$ of the left child is outside, since $\varepsilon_1<\frac16$. Given what is revealed, $Z\sim N(\sigma,s^2)$ with $s^2=2-\frac uw$ and
$$\sigma=\sqrt{ul}\Bigl(\frac{B(wl)}{wl}-\frac{B(ul)}{ul}\Bigr),$$
where $B$ is $W$ minus the chord of the root. So the mean gain is at least $\eta(u)-c\sigma^2$. The right child is the same by symmetry. As $\eta$ increases with $u$ and $l$, and $a/s^2$ too, it remains to show $E\sigma^2\le e_1$ for the chosen $u$. Write
$$|\sigma|\le\sqrt{ul}\Bigl(\frac{|B(ul)-B(wl)|}{wl}+|B(ul)|\frac{u-w}{uwl}\Bigr).$$
*First term.* $B$ on the window has smaller increments than Brownian motion: Brownian motion is $B$ plus an independent symmetric linear term, so by Anderson's inequality the supremum is stochastically smaller. For Brownian motion $E\sup_{t\le T}W^2=2\,C_{\mathrm{Catalan}}T<1.84\,T$, here with $T=2\varepsilon_1l$.
*Second term.* The greedy cut has at most the noise of the middle cut, because the signal is largest in the middle: $Z_{\hat p}^2\le Z_{1/2}^2$. So $E\,B(ul)^2\le\frac l4E\,Z_{1/2}^2=\frac l4$. Minkowski's inequality gives $e_1$. $\square$

$A$ is computed as an upper sum over cells for three independent normal variables, and the rest has closed forms. [Code](../sim/window_fixed/greedy.py).

## What is lost where, and what stays open

1. **Windows below $0.005$.** The greedy gain is of order $\sqrt\varepsilon$, and near $\varepsilon=0.005$ it falls below the fixed losses of the two bounds. The limit theorem covers $\varepsilon\to0$ for each $l$, but it gives no explicit $\varepsilon_0$, so there may be a gap between the two results.
2. **Wide windows, such as the middle half.** The loss is in Proposition 1. Revealing the whole window leaves too little fresh noise for the children: at $\varepsilon=\frac18$ the bound is already below $0.2$ per length, against a simulated $0.74$ at $l=16$. At $\varepsilon=\frac14$ a child longer than $\frac13$ of its parent has part of its own window revealed, so $s=0$ there and the bound gives it no noise at all. A proof for the middle half needs something that does not reveal the window.
3. **Long intervals.** Proposition 1 works for every $l$, and at $l=16$ gives $0.58$ per length for $\varepsilon\le\frac1{64}$, above the simulated $0.48$ for greedy at $\frac1{64}$. So only the greedy half is missing. Proposition 2 uses two levels of a bin whose path is fresh. In a long tree the lower bins are conditioned at both ends, and the bound for the shift $\sigma$ would have to be carried down all levels. Even with no loss from that, four bins of length $4$ at the bound of Proposition 2, about $0.44$ per length, plus the $3$ cuts above them at noise $1$ each, $\frac3{16}$ per length, give about $0.63$. That is not below $0.58$. One must also use that greedy lowers the noise at the *upper* cuts.

So the gap that is proved is for a fixed bin length, not for the cost per length of long trees.
