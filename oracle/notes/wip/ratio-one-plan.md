# Plan: ratio one on all grids $T\ll G\ll n^{3/4}$ by forgetting across scales

**Status.** A plan by an AI agent. Nothing here is proved. It attacks the open points (D), (E) and "from the sample to the limit problem" of [ratio-one.md](../ratio-one.md) (RO). Notation as there: $T=n^{1/3}$, $\lambda=G/T$, $w=\lambda^{-2/5}$, $J=Tw^{-1/2}$, and the limit problem of RO, section 2 (Poisson points $(\ell,z)$ of intensity one, the stable-$\frac12$ clock $\tau$, step cost $\frac{(\Delta t)^3}{12}+\frac{(\Delta z)^2}{\Delta t}+\beta$).

## The idea

Earlier attempts compared the optimal chains for two prices, or for $f$ and $g$, in the same sample. These chains need not agree: simulation says that they separate on a positive share for $G/T\gg nb^3$, while the counts still agree. Or they used a union bound over the places a chain can choose, which loses against the merging probability.

**Fix the place and compare laws instead.** Fix a deterministic $\ell_0$. Look at the optimal chain near $\ell_0$ through scales $r_k=2^k$ in $\ell$ (time $r^2$, height $r^{3/2}$, cost $r$). What is outside scale $r_k$ acts on the inside only through a state $S_k=(A_k,B_k)$: the least cost $A_k(z)$ of reaching height $z$ on the left edge, and $B_k(z')$ on the right edge. The inside is independent of $S_k$.

* **Invariance.** The Poisson process is invariant in law under $z\mapsto z+c+vt$, and the cost changes by boundary terms. So for two states $S,S'$ the two insides can be coupled so that their relevant windows of heights are aligned. The windows need not be close to each other in the same sample.
* **Regeneration.** At each scale there should be an event of probability at least $p>0$ on which every relevant chain passes through one given point left of $\ell_0$ and one right of it. (At a gap of length $\Delta$: one point at distance $\ll\Delta^{-3/2}$ from the gap, no other within a large multiple of this in a height window $K\Delta^{3/4}$.) After it the state forgets $S_k$, up to shift and shear.
* **So the law of the chain near $\ell_0$ forgets the state at scale $r_k$ at rate $(1-p)^k$**, uniformly in $L$ and in $|\beta|\le b$.

## What would follow

1. $\mathbb E N_L(\beta)/L=\nu_r(\beta)+o(1)$ as $r\to\infty$, uniformly in $L\ge r$ and $|\beta|\le b$, where $\nu_r$ is computed in a box of scale $r$. For fixed $r$ the optimum is almost surely unique, so $\nu_r$ is continuous in $\beta$. **A uniform limit of continuous functions is continuous.** So $\nu=\lim\nu_r$ exists and is continuous at $0$. This is (D), and (E) by integration.
2. Decorrelation of two far places gives $N_L/L\to\nu(0)$ in probability.
3. In the sample, a pilot with a consistent slope changes the problem at scale $r$ by a shift, a shear, and a curvature that is small and shrinks geometrically with the scale. So $f$ and $g$ have the same local law. This would give $m_g/m_f\to1$, and even $m_f/J\to c_*\int(f'^2/f)^{4/15}$ with $c_*$ a multiple of $\nu(0)$.

## Where it can break

* **(T) Tightness of the state.** Regeneration needs that, for most scales, the chains that can win lie in one height window of size $Kr^{3/2}$, chosen from the outside. A second window at distance $d\gg r^{3/2}$ that ties to within $O(r)$ would spoil it. It is enough that the probability of this is at most $\epsilon(K)\to0$ uniformly in $k$ and $L$: then by Markov's inequality most scales are good outside probability $2\epsilon$, and no rate is needed. Alternatively let the number of such windows be tight, and let the inside favour the right one with positive probability. All costs are infinite in mean (RO, Theorem 4), so only differences, with the same clock, can be used.
* **The clock.** $\tau$ is common to all heights in the limit problem. In the sample the local time belongs to the curve $Z-u$. There the place should be a deterministic natural time $t_0$, a cell of length $\rho$ is visited with probability of order $\sqrt\rho$, and the chain in the scale is one with killing. One needs the ratio of the visiting probabilities for $f$ and $g$ to tend to one as well.
* **The pilot uses the same sample.** The inside is then not independent of $g$. Moving mass $\sqrt{n/G}$ observations between two neighbouring cells changes a kernel pilot by a dipole. A rough count gives a change of at most $\lambda^{-3/2}$ in all cost differences for $b\ge1/T$, against the unit $w^3=\lambda^{-6/5}$. To be checked. Resampling a whole window at once is a larger change.
* **Interval length.** The top scale is natural time one, so there are about $\log_2(1/w)$ scales in time. It tends to infinity as soon as $G\gg T$.
