# Does plain greedy splitting wave? Theory

*Written by an AI agent. No human has read this. A second AI agent has read the proofs of Theorems 1, 2 and 4 and found them correct. Theorem 3 and Proposition 5 have not been refereed. No literature search was done for this note.*

**Answer.** The question of [open problem 4](../open-problems.md#4-does-greedy-splitting-have-a-constant) stays open. We have no proof that the profile $p$ of plain greedy splitting is constant, and none that it is not. What is proved:

1. At every finite resolution there is a wave, without exceptions. Halve the bins down to length $B$, then split greedily with cuts on $n$ equal cells. The profile is never constant, for any $B$ and any $n\ge2$ (Theorem 1). This uses none of the drafts.
2. There is an exact formula for the derivative in the noise level. It corrects the formula in problem 4 by one term, which comes from ties (Theorem 2).
3. For the middle rule all high harmonics are nonzero, with an explicit size, and no computer is needed (Theorem 3). This is the plan "look at large $k$", carried out for a simpler rule.
4. If each bin may be cut at the fractions $\frac in$ of its own length, $n$ even, a profile exists without any draft (Theorem 4). For $n=4,8,16$ it waves in simulations.

For plain greedy itself there is one conditional statement (Proposition 5) and a guess for the size of the wave.

**Setting.** A bin of length $l$ costs $\frac{l^3}{12}+\frac{(\Delta W)^2}l$. $C(l)$ is the mean final cost per length from $[0,l]$. A cut at distance $x$ from the left end gains
$$
\frac{l\,x(l-x)}4-\frac{l\,R(x)^2}{x(l-x)},
$$
where $R$ is $W$ minus its chord. The *middle rule* allows only $x=\frac l2$. Its cost is $C_m$ and its profile $P_m(s)=\lim_jC_m(2^{j+s})$. Put $\kappa_k=\frac{2\pi k}{\log2}$ and $\widehat P_k=\int_0^1P(s)e^{-2\pi iks}ds$.

Two bounds hold for every rule that only makes cuts that lower the cost:
$$
\frac1l\le C(l)\le\frac1l+\frac{l^2}{12}.\tag{1}
$$
The right side is the cost of the uncut bin. For the left side, $\sum_i(\Delta_iW)^2/l_i\ge(\Delta W)^2/l$ by Cauchy's inequality.

## 1. Proved

All of this section is **Paper**.

### Theorem 1 (finite resolution, no exceptions)

**The rule.** Fix $B>0$ and $n\ge2$. Halve every bin longer than $B$. Divide each bin that results into $n$ equal cells. From then on cut greedily, with cuts at cell ends only. Each bin may also toss a coin, and use the middle instead of the best cut with probability $1-\theta$, if the middle is a cell end.

**Theorem 1.** *The mean cost per length from $[0,2^{j+s}]$ does not depend on $j$ for large $j$. As a function of the phase $s$ it is not constant. It takes each value for only finitely many $s$ in a period. This holds for every $B$, $n$ and $\theta\in[0,1]$.*

*Proof.* The halvings do not look at $W$. So the cost per length is $C^{(n)}(l')$, where $l'$ is the one number $2^{i+s}$ in $(\frac B2,B]$, and $C^{(n)}(l)$ is the cost per length of the rule on $n$ cells from $[0,l]$.

Divide lengths by $l$ and costs by $l^3$. A bin of relative length $\lambda$ and increment $\Delta$ costs $\frac{\lambda^3}{12}+\frac{\Delta^2}\lambda$, where $\Delta$ is now an increment of $y=l^{-3/2}W(l\,\cdot)$. All decisions depend on $y$ alone. So
$$
C^{(n)}(l)=l^2\int_{\mathbb R^n}F(y)\,\Bigl(\frac{n}{2\pi v}\Bigr)^{n/2}e^{-n|y|^2/(2v)}\,dy,\qquad v=l^{-3},
$$
with one fixed function $0\le F(y)\le\frac1{12}+(\sum y_i)^2$ of the $n$ cell increments. The integral converges locally uniformly for $\mathrm{Re}\,\frac1v>0$. So $C^{(n)}$ is analytic in the sector $|\arg l|<\frac\pi6$, which contains $(0,\infty)$. If it took one value infinitely often in $[\frac B2,B]$, it would be constant on $(0,\infty)$. But $C^{(n)}(l)\to\infty$ as $l\to0$ by (1). $\square$

*What it adds.* [Theorem 1 of the constancy note](../notes/greedy-profile-constancy.md#1-mixing-in-the-middle-rule) treats continuous cuts below $B$, and leaves finitely many exceptional $\theta$. Plain greedy, $\theta=1$, could be one of them. On a grid there are no exceptions.

*What it does not say.* If the drafts hold, letting $n\to\infty$ and then $B\to\infty$ gives the profile $p$ of plain greedy splitting. A limit of nonconstant functions can be constant.

### Theorem 2 (the derivative in the noise level)

Keep $n$ cells in $[0,l]$, as above. Multiply the path by $\sigma>0$. Let $N(l)$ be the noise part of $C^{(n)}(l)$, that is the mean of $\frac1l\sum(\Delta W)^2/l_i$ over final bins.

As $\sigma$ grows, the tree of a fixed path changes only at *ties*: two cuts of a bin have the same gain, or the best gain is zero. At a tie the cost after the next step is the same for both choices. But the later gains differ, so the final cost jumps. Let $J(l)$ be half the mean sum of these jumps per unit of $\log\sigma$ at $\sigma=1$, per length.

**Theorem 2.** *For all $l>0$*
$$
N(l)+J(l)=\frac{2C^{(n)}(l)-l\,\frac{d}{dl}C^{(n)}(l)}3 .\tag{2}
$$
*Write $J=J_{\rm stop}+J_{\rm switch}$ for ties with "no cut" and between two cuts. Then $J_{\rm stop}\ge0$. For the middle rule $J=J_{\rm stop}\ge0$.*

*Proof.* Let $C_v$ be the cost per length with variance $v=\sigma^2$. Brownian scaling gives $C_v(l)=v^{2/3}C_1(lv^{-1/3})$. So $v\,\partial_vC_v$ at $v=1$ is the right side of (2).

Now fix the path. A cut has gain $a-\sigma^2b$ with $a>0$, $b\ge0$. So for almost every path there are finitely many ties on a compact set of $\sigma$, one at a time. Between ties the partition is fixed and the cost is bias plus $\sigma^2$ times noise. Hence its derivative in $\sigma$ is $\frac2\sigma$ times the noise part. Take means and use $v\,\partial_v=\frac\sigma2\partial_\sigma$. The left side is analytic and the mean noise part is continuous in $\sigma$. So the mean sum of jumps has a continuous density, and (2) follows.

Every gain falls as $\sigma$ grows. So a tie with "no cut" always turns a cut into a stop. The later gains in the two parts are lost, and the cost jumps up. $\square$

*Which rules have $J=0$?* A rule that minimizes the final cost over a fixed family has no jumps at its ties. That is the formula in problem 4. Greedy splitting makes its choice by the next gain, and $J$ is the price of this.

**Consequences.** Suppose (2) holds for the profile, with parts $N$ and $J$ of period one. Then
$$
\widehat N_k+\widehat J_k=\Bigl(\frac23-\frac{2\pi ik}{3\log2}\Bigr)\widehat P_k,\qquad \int_0^1(N+J)=\frac23\int_0^1P .\tag{3}
$$
So $P$ is constant exactly when the waves of $N$ and $J$ cancel. For the middle rule (3) is unconditional, since all doubling differences are super-exponentially small. For plain greedy it needs that the limits may be exchanged with the derivative, and this we have not proved.

### Theorem 3 (high harmonics of the middle rule)

**Theorem 3.** *As $k\to\infty$*
$$
\widehat{P_m}(k)=\frac{32^{w_k}\,\Gamma(w_k)}{18\sqrt{2\pi}\,\log2}\,\bigl(1+O(k^{-1/6})\bigr),\qquad w_k=\frac16-\frac{i\kappa_k}3 .
$$
*In particular $\widehat{P_m}(k)\ne0$ for all large $k$, and*
$$
2\,|\widehat{P_m}(k)|\sim\frac{32^{1/6}}{9\log2}\Bigl(\frac{\kappa_k}3\Bigr)^{-1/3}e^{-\pi^2k/(3\log2)} .
$$

So $P_m$ is not constant, and this follows without the interval computation behind [`midpoint_wave`](../lean/RandomCuts/Wave.lean). Also $P_m$ extends to an analytic function for $|\mathrm{Im}\,s|<\frac\pi{6\log2}$, and to no wider strip.

*Proof.* Write $C$ for $C_m$, $t=l^{3/2}/4$, $\phi$ for the normal density, $p=\mathrm{erf}(t/\sqrt2)$, $q=1-p$, $d=2t\phi(t)$. The [recursion](../notes/greedy-period.md#a-nearby-rule-with-genuine-periodicity) is
$$
D(l):=C(l)-C(\tfrac l2)=q\Bigl(\frac1l+\frac{l^2}{12}-C(\tfrac l2)\Bigr)-\frac dl .
$$
*Step 1, analytic continuation.* For $g=C-\frac1l$ it reads $g(l)=\frac{q\,l^2}{12}+p\,g(\frac l2)+\frac{p-d}l$. Near $0$ we have $p=O(|l|^{3/2})$ and $p-d=O(|l|^{9/2})$. So iteration converges, $g$ is analytic for $|\arg l|\le\frac\pi4$, and $g=O(|l|^2)$ at $0$.

*Step 2, size in the sector.* Let $S$ be the set of $l$ with $|l|\ge1$, $|\arg l|\le\frac\pi5$ and $\mathrm{Re}\,l^3\ge-1$. It contains the closed sector $|\arg l|\le\frac\pi6$, $|l|\ge1$. If $l\in S$ and $|l|\ge2$, then $\frac l2\in S$. Let $r=|l|$. On $S$, $\phi(t)$ is bounded and $q=\frac{2\phi(t)}t(1+O(r^{-3}))$. The recursion gives $|C(l)|\le(1+Kr^{-3/2})|C(\frac l2)|+Kr^{1/2}$, so $C=O(r^{1/2})$. Since $\frac{q\,l^2}{12}$ is $\frac23l^{1/2}\phi$ to first order and $\frac dl=\frac12l^{1/2}\phi$,
$$
D(l)=\lambda(l)+O(r^{-1}|\phi|),\qquad\lambda(l)=A\,l^{1/2}e^{-l^3/32},\quad A=\frac1{6\sqrt{2\pi}} .
$$
Sum this over $\frac l2,\frac l4,\dots$ down to length of order one: $C(\frac l2)=\sum_{i\ge1}\lambda(2^{-i}l)+O(1)$. Put it into the term $-q\,C(\frac l2)$:
$$
D=\lambda+\mu+\rho,\qquad \mu(l)=-\frac{8A}{\sqrt{2\pi}}\sum_{i\ge1}2^{-i/2}\,l^{-1}e^{-c_il^3},\quad c_i=\frac{1+8^{-i}}{32},\qquad \rho=O(r^{-3/2}|\phi|).
$$
A disc of radius $cr^{-2}$ about a point of the closed sector stays in $S$, up to a change of the constant in its definition, and $|\phi|$ changes there by a bounded factor. So Cauchy's estimate gives $|l\rho'(l)|=O(r^{3/2}|\phi|)$.

*Step 3, Mellin transform.* Summing $g(2^jl)-g(2^{j-1}l)$ over all $j$ gives
$$
\widehat{P_m}(k)=\frac1{\log2}\int_0^\infty\bigl(g(l)-g(\tfrac l2)\bigr)l^{-i\kappa}\frac{dl}l,\qquad\kappa=\kappa_k .
$$
Here $g(l)-g(\frac l2)=D(l)+\frac1l$. The same function of $z$ is given by $M(z)=\int_0^\infty D(l)\,l^{z-1}dl$ for $1<\mathrm{Re}\,z<4$, continued to $z=-i\kappa$: the term $\frac1l$ on $[0,1]$ and on $[1,\infty)$ continues to $\frac1{z-1}$ and $-\frac1{z-1}$.

* The part $\lambda$ gives $\frac A3\,32^{(z+1/2)/3}\,\Gamma\bigl(\frac{z+1/2}3\bigr)$, which is the claimed main term. By Stirling its size is of exact order $\kappa^{-1/3}e^{-\pi\kappa/6}$.
* The part $\mu$ gives a sum of terms $2^{-i/2}c_i^{(1-z)/3}\,\Gamma\bigl(\frac{z-1}3\bigr)$. At $z=-i\kappa$ it is $O(\kappa^{-5/6}e^{-\pi\kappa/6})$.
* For $\rho$ turn the path of integration to $\arg l=-\beta$, $\beta=\frac\pi6-\frac1\kappa$. There $|l^{-i\kappa}|=e\cdot e^{-\pi\kappa/6}$ and $|\phi|\le e^{-cr^3/\kappa}$. Integrate by parts once. Near $0$, $\rho=\frac al+O(r^{1/2})$ with a constant $a$, and the derivative behaves accordingly. The term $\frac al$ gives $O(\kappa^{-1}e^{-\pi\kappa/6})$. The rest is at most
$$
\frac{K}{\kappa}e^{-\pi\kappa/6}\Bigl(1+\int_1^\infty r^{3/2}e^{-cr^3/\kappa}\frac{dr}r\Bigr)=O(\kappa^{-1/2}e^{-\pi\kappa/6}).
$$
Compared with the main term, $\rho$ is smaller by $\kappa^{-1/6}$. $\square$

**Why it works.** For large $l$ one rare event dominates $D(l)$: the middle does not help. It has the factor $e^{-l^3/32}$. In the complex plane this factor stops decaying at $\arg l=\frac\pi6$, and there the sum over octaves diverges. The same happens for any rule if $D(l)=A\,l^me^{-al^3}$ to first order up to the edge of the sector, with $A\neq0$ and control of the error as above. Then $a$ does not matter for the exponential rate in $k$.

### Theorem 4 (cuts at fractions of the bin)

Fix an even $n$. Every bin of length $l$, at every stage, may be cut at $\frac{il}n$, $0<i<n$, and nowhere else. The best of these cuts is made if it helps. Let $C_n(l)$ be the mean cost per length. For $n=2$ this is the middle rule. For $n\to\infty$ and a fixed start it should approach plain greedy splitting.

**Theorem 4.** *There is $K$ with $|C_n(l)-C_n(\frac l2)|\le Kl^2e^{-l^3/(16n^2)}$ for $l\ge1$. So $P_n(s)=\lim_jC_n(2^{j+s})$ exists, uniformly in $s$.*

*Proof.* The middle has bias gain $\frac{l^3}{16}$, and every other cut at least $\frac{l^3}{4n^2}$ less. If the middle is not chosen, then $\frac{4R(l/2)^2}l\ge\frac{l^3}{4n^2}$. Here $R(\frac l2)^2=\frac l4Z^2$ with $Z$ standard normal. So this event has probability at most $2e^{-l^3/(8n^2)}$. Outside it, the cost is the sum of the costs of the trees from the two halves. These trees are functions of $W$ on the halves, defined on every path, each with mean cost $\frac l2C_n(\frac l2)$. So $l\,|C_n(l)-C_n(\frac l2)|$ is at most the mean of the three costs on the event. Each cost is at most that of its uncut bin, which has second moment $O(l^6)$. Use Cauchy–Schwarz. $\square$

### Proposition 5 (continuous cuts below $B$, conditional)

Let $C^{[d]}(l)$ be the cost per length from $[0,l]$ with all cuts allowed, stopped after $d$ generations.

**Proposition 5.** *Assume that every compact interval in $(0,\infty)$ has a complex neighbourhood on which all $C^{[d]}$ are analytic, with $|C^{[d]}|\le M^{d+1}$ for some $M$. Then $C$ is analytic on $(0,\infty)$. So for every $B>0$ the rule "halve above $B$, then split greedily with all cuts" has a nonconstant profile.*

*Proof.* On the real line $|C^{[d+1]}-C^{[d]}|\le2^{-d}l^2/12$, by the [factor two bound](../notes/greedy-certificate.md#1-deterministic-truncation). By the two-constants theorem the difference is at most $K\,2^{-d\omega}M^{(d+2)(1-\omega)}$ at a point with harmonic measure $\omega$. Near the inside of the interval $\omega$ is close to $1$, so the series converges there uniformly. The limit is analytic. Now argue as in Theorem 1. $\square$

$M$ may be as large as one likes. We have not proved the assumption, see dead end 2.

## 2. Checks and numbers

[Program](greedy-wave.py) for the exact parts, [program](greedy-wave.cpp) for the simulation, [output](greedy-wave.txt).

**Theorem 3** (numerical evaluation of the recursion):

| $k$ | $2\lvert\widehat{P_m}(k)\rvert$ | Main term | Ratio, complex |
|--:|--:|--:|--:|
| 1 | $2.134\cdot10^{-3}$ | $1.717\cdot10^{-3}$ | $0.16-1.23i$ |
| 2 | $1.080\cdot10^{-5}$ | $1.183\cdot10^{-5}$ | $0.34-0.85i$ |
| 3 | $7.76\cdot10^{-8}$ | $8.97\cdot10^{-8}$ | $0.47-0.72i$ |
| 10 | $2.132\cdot10^{-22}$ | $2.237\cdot10^{-22}$ | $0.90-0.31i$ |
| 80 | $5.724\cdot10^{-167}$ | $5.739\cdot10^{-167}$ | $0.996-0.056i$ |

The size is right within 25 percent from $k=1$ on. The phase converges slowly.

**Theorem 2** for the middle rule, with $J$ from its own recursion: both sides of (2) agree to 18 digits at $l=1,2,3,5,20,27$. Over a period the means of $C,N,J$ are $0.7224$, $0.4715$ and $0.0101$. The first harmonics of $N$ and $J$ have amplitudes $5.3\cdot10^{-3}$ and $1.8\cdot10^{-3}$. So the wave of $J$ is a third of that of $N$, although the mean of $J$ is only a fiftieth of that of $N$.

**Theorem 4** (**Simulation**). First harmonic of $C_n$, one standard error per coefficient:

| $n$ | Start | Mean | Amplitude, $10^{-6}$ | Error |
|--:|--:|--:|--:|--:|
| 2 | 16 to 32 | 0.723 | 2191 (exact: 2134) | 140 |
| 4 | 16 to 32 | 0.573 | 1236 | 58 |
| 8 | 16 to 32 | 0.471 | 969 | 80 |
| 16 | 16 to 32 | 0.402 | 478 | 99 |
| 32 | 16 to 32 | 0.360 | 302 | 144 |
| 3 | 16 to 32 | 0.573 | 200 | 66 |
| 3 | 64 to 128 | 0.573 | 141 | 99 |
| 5 | 64 to 128 | 0.495 | 283 | 126 |

The wave gets smaller as $n$ grows, but it is clear for $n=4$, $8$ and $16$. At $n=32$ it is not clear ($p\approx0.11$). For odd $n$ there is no middle. At $n=3$ there is a weak signal from the shorter start ($p\approx0.01$) and none from the longer one ($p\approx0.37$). At $n=5$ it is open ($p\approx0.08$).

## 3. Not proved

**The hint in problem 4.** There one reads a wave of $p$ from the wave of $N$, by (3) with $J=0$. For greedy $J$ is not zero. From the [table of parts](../sim/greedy_profile/parts.txt) its mean is about $0.005$ to $0.007$. (The mesh there is fixed per unit of length. So (2) has one more term for the change of $C$ with the mesh, about $-0.001$, and this explains the range.) A wave of $J$ of less than one percent of its mean would be enough to cancel the one seen in $N$. In the middle rule $J$ does wave, by 18 percent of its mean. So the waves of bias and noise are *no evidence* for a wave of $p$.

**Conjecture A.** $P_n$ is not constant for every even $n$. By the remark after Theorem 3 it is enough to find the first order of $D(l)$ near the edge of the sector, and to show that its factor $A_n$ is not zero. The event is a tie between the middle and the cut next to it. What remains is the difference of the mean later gains after the two choices. We did not compute it.

**Conjecture B.** $P_n$ is constant for every odd $n$. Long bins are then cut at $\frac{n-1}{2n}$ or $\frac{n+1}{2n}$, and the noise decides which. So the logarithm of the length of the bin at a random point makes random steps, whose sizes do not lie in a lattice, and a renewal theorem should make the phase uniform. The gap in this argument: the choice says something about the path inside the longer part, so the steps are not independent.

If both hold, constancy depends on whether the long bins forget. It does not depend on the noise in the short ones. Even and odd $n$ should both approach plain greedy for a fixed start. They differ in the limit of long starts, as soon as $l$ is large against $\sqrt n$. Plain greedy is like even $n$: its cuts miss the middle by $O(l^{-2})$ in relative terms, which is summable.

**Conjecture C, the size of the wave** (a heuristic). In plain greedy splitting a bin of length $l$ stays whole only if $|R(x)|\ge\frac{x(l-x)}2$ for all $x$. The path must stay beyond a parabola. By Girsanov's formula and the lowest eigenvalue of the Airy operator this has probability about $e^{-l^3/24-cl}$, $c=2.338\cdot2^{-1/3}=1.856$, up to powers of $l$. For the middle rule it is enough to be beyond the parabola at one point, so there is no term $cl$. Put $e^{-l^3/24-cl}$ in place of $e^{-l^3/32}$ in step 3. The saddle point is at $|l|=2\kappa^{1/3}$, and the $k$-th harmonic gets the size
$$
e^{-\pi\kappa/6}\,e^{-\sqrt3\,c\,\kappa^{1/3}} .
$$
This is $1.1\cdot10^{-5}$ for $k=1$ and $1.6\cdot10^{-8}$ for $k=2$, up to unknown factors. It agrees with the bound $2.9\cdot10^{-5}$ from simulations, and it says why the wave is so much smaller than for the middle rule. It has two weak points. The unknown factor can be far from one. And other rare events have the same rate $e^{-\pi\kappa/6}$ and perhaps a smaller loss $c$. We did not rule them out.

## 4. Dead ends

1. **A symmetry or martingale.** Theorem 2 is the exact identity that scaling gives. It links three unknown waves and forces none of them to vanish. We found no other identity. It also does not help simulations: $N+J$ is the derivative of the loss, so an estimate of it has the same information as the loss at all phases.
2. **Analyticity for continuous cuts.** The proof of Theorem 1 bounds the complex Gaussian weight by $(\cos 3\varphi)^{-n/2}$, $\varphi=\arg l$, which explodes with the number of cells. The limit $n\to\infty$ is only known to converge at a polynomial rate, so interpolation as in Proposition 5 fails for it. Generations instead of cells would work, as the rate there is $2^{-d}$. But then one needs the bound $M^{d+1}$ with continuous cuts. After $d$ cuts the path is confined between curves from $d$ ancestors. Girsanov's formula can move one curve at a time, but not two that confine the path from both sides: that changes the quadratic variation. An argument with the heat equation between moving curves looks possible. The curves have square-root ends, and the strips can be arbitrarily thin. We stopped there.
3. **From all $B$ to $B=\infty$.** One can make Theorem 1 quantitative for fixed $n$: a small swing on $(\frac B2,B]$ would force a small swing at length one, which is false. But harmonic measure in the sector decays like $e^{-3\log B}$, so the lower bound for the swing is only $e^{-KB^3}$. The error of stopping the halving at $B$ is bounded by $B^{-1/2+\epsilon}$ in the [drafts](../notes/greedy-entrance-rates.md). The first does not beat the second.
4. **Large $k$ for plain greedy.** Theorem 3 needs $D(l)$ near the edge of the sector. For the middle rule $D(l)$ is one rare event. For plain greedy $D(l)$ should decay only like a power of $l$, as cuts miss the middle a little at every scale and as the ends of the root cost something. These terms should not limit the sector, but they hide the rare event. One would need $C$ in the complex sector first, which is dead end 2, and then a uniform expansion there.
5. **A contradiction from growth alone.** Suppose $P_n$ is constant. Then $C_n-c$ decays like $e^{-8al^3}$, if $D$ decays like $e^{-al^3}$. An analytic function in the sector may do this, for example $e^{-8al^3}$. So theorems of Carlson or Phragmén–Lindelöf type give nothing without the factor $A_n$.
6. **An explicit bound for $\sup|p(s)-p(t)|$.** We have none. The estimates in the drafts hide large constants, and the [bracket](../notes/greedy-certificate.md#3-a-bracket-for-arbitrarily-large-roots) has the constant $6000$ in it. Identity (2) would bound $p'$ if one could bound $J$. For greedy we know the sign of $J_{\rm stop}$ only.

## 5. Next step

Conjecture A for $n=4$. It is a finite computation with Gaussian variables, and it would show that a rule with a real choice among cuts waves for ever. After that, the assumption in Proposition 5 for $d=1$ and $d=2$, to see whether the bound per generation is true.
