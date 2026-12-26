# A first estimate that is good at practical sample sizes

*By an AI agent. The proofs are not refereed and not in Lean. No literature search was made. The parts are standard (Bayesian mixtures over trees, fractional posteriors), and nothing here is claimed to be new.*

The rule of [bounded-variation.md](bounded-variation.md) has the oracle's constant for every density of bounded variation, but it is poor in practice. Here the first estimate $q$ is an average over dyadic trees with constants and lines, weighted by likelihood, and averaged over shifts of the dyadic grid. The final histogram is the one closest to $q$, as before. Section 2 has the theorem, section 4 the simulation.

## 1. The rule

$X_1,\dots,X_n$ are independent with density $f$ on $[0,1]$. Fix $\alpha\in(0,1)$ and a number of shifts $S$. The program has $\alpha=0.9$ and $S=16$. Choose $J$ with $n\le2^J\le4n$ and count the sample in $2^J$ equal cells. A model is a density that is constant on cells.

**The tree.** The root is an interval of length $2$ that contains $[0,1]$. Its left end is $-\sigma$, where $\sigma\in[0,1)$ is the shift, rounded to a cell. Nodes are halved. Only the part inside $[0,1]$ counts, and $w$ is the length of this part. A node with only one half inside $[0,1]$ passes to that half. Any other node with more than one cell is

* *split* with probability $\frac12$. The left half gets the share $\frac{1+t}2$ of the mass of the node;
* a *constant* with probability $\frac14$;
* a *line* with probability $\frac14$, if it has at least four cells: the density is proportional to $1+tu$, where $u\in(-1,1)$ is the position in the node, taken at the midpoints of the cells.

A single cell is a constant.

**The numbers $t$** are independent, symmetric on $[-1,1]$, with
$$P(|t|\le x)=\frac1Z\Bigl(1-\frac1{1+\log(1+x/\tau)}\Bigr),\qquad\tau=(nw+1)^{-1/2},\qquad Z\text{ so that }P(|t|\le1)=1 .$$
So half of the prior is near the noise level $\tau$, and the tail is as heavy as $1/(x\log^2x)$. There is nothing to tune.

*Nodes cut off by $0$ or $1$.* Let the two parts have relative lengths $r_1+r_2=1$. With probability $\frac12$ the left share is $r_1+\min(r_1,r_2)\,t$. With probability $\frac12$ it has density $r_2/r_1$ on $[0,r_1]$ and $r_1/r_2$ on $[r_1,1]$. The mean is $r_1$ in both cases.

**The estimate.** Let $\Pi_\sigma$ be this prior and $L(g)=\prod_ig(X_i)$. Then
$$q_\sigma=\frac{\int g\,L(g)^\alpha\,d\Pi_\sigma(g)}{\int L(g)^\alpha\,d\Pi_\sigma(g)},\qquad q=\frac1S\sum_\sigma q_\sigma .$$
The sum over all trees is a recursion from the cells up to the root, and $q_\sigma$ follows from a second pass down. Each node needs only two integrals over one variable.

**The histogram.** $\widehat H$ is the histogram of the full sample with the smallest $\|\widehat H-q\|$.

**The safe version.** For zeros of $f$ the proof needs two changes. Fix $\theta_0\in(0,1)$, for example $\theta_0=0.05$.

* *Uniform points.* Add $m=\lceil n\theta_0/(1-\theta_0)\rceil$ independent uniform points to the sample. Let $\tilde q$ be the estimate from all $N=n+m$ points, with $\theta=m/N$. It estimates $f_1=(1-\theta)f+\theta$. Use $(\tilde q-\theta)/(1-\theta)$.
* *Cap.* Clip this to $[0,\widehat B]$, where $\widehat B$ is twice the largest height of the histogram with $\lceil n^{3/4}\rceil$ equal bins.

## 2. The theorem

> **Theorem.** Let $f$ be a density of bounded variation on $[0,1]$. Let $\alpha\in(0,1)$, $S$, the shifts and $\theta_0\in(0,1)$ be fixed. If $q$ is the first estimate of the safe version, then
> $$n^{2/3}\,\mathbb E\int(q-f)^2\to0 .$$
> If $f\ge c$ for some $c>0$, this also holds without the uniform points, that is, for the rule of section 1 with the cap.

> **Corollary.** Let $\widehat H$ be a fit of the full sample for which $\|\widehat H-q\|^2$ is within $\frac1{n+1}$ of the infimum. Then $n^{2/3}\,\mathbb E\int(\widehat H-f)^2\to C\int(f|f'|)^{2/3}$, the limit of the oracle.

*Proof of the corollary.* This is `near_sharp` in [Fit.lean](../lean/JumpRisk/Fit.lean) with `oracleLimit`: any $q$ with risk $o(n^{-2/3})$ gives the oracle's limit, and it may use the same sample. If uniform points are used, $q$ depends on them too. The bound $\|\widehat H-f\|\le\|H-f\|+2\|q-f\|+(n+1)^{-1/2}$ holds for every fit $H$ and every value of the points. Take the infimum over $H$ and then the $L^2$ norm over sample and points. The lower bound holds since no fit is better than the oracle. $\square$

The theorem is for exact integrals. The numerical shortcuts of the program are listed in section 3.

### Step 1. A bound for the mixture

Let $Y_1,\dots,Y_N$ be independent with density $h$, let $\Pi$ be a measure of total mass at most $1$ on densities, $\Pi_\alpha\propto L^\alpha\Pi$, and $\bar q=\int g\,d\Pi_\alpha$. Write $H^2(g,h)=\int(\sqrt g-\sqrt h)^2$ and $K(h,g)=\int h\log(h/g)$.

> **Lemma 1.** For $\frac12\le\alpha<1$ and every probability $\rho$ on densities
> $$\mathbb E\,H^2(\bar q,h)\le\frac1{1-\alpha}\Bigl\{\alpha\int K(h,g)\,d\rho(g)+\frac{K(\rho,\Pi)}N\Bigr\}.$$

*Proof.* Let $A(g)=\int g^\alpha h^{1-\alpha}\le1$ and $D=-\log A$. Since $\mathbb E\prod_i(g/h)^\alpha(Y_i)\le A(g)^N$, Fubini gives $\mathbb E\int e^{Z_g}d\Pi\le1$ with $Z_g=\alpha\log\frac{L(g)}{L(h)}+ND(g)$. By the variational formula for $\log\int e^{Z}d\Pi$ and Jensen's inequality
$$\mathbb E\Bigl\{\int Z_g\,d\Pi_\alpha-K(\Pi_\alpha,\Pi)\Bigr\}\le0 .\tag{1}$$
$\Pi_\alpha$ maximizes $\rho\mapsto\alpha\int\log L\,d\rho-K(\rho,\Pi)$. So (1) implies
$$N\,\mathbb E\int D\,d\Pi_\alpha\le\alpha N\int K(h,g)\,d\rho+K(\rho,\Pi).$$
For $\alpha\ge\frac12$ write $g^\alpha h^{1-\alpha}=g^{2\alpha-1}(\sqrt{gh})^{2-2\alpha}\le(2\alpha-1)g+(2-2\alpha)\sqrt{gh}$. So $A\le1-(1-\alpha)H^2$ and $D\ge(1-\alpha)H^2(g,h)$. Finally $H^2$ is convex in $g$. $\square$

For $\alpha<\frac12$ use $g^\alpha h^{1-\alpha}\le(1-2\alpha)h+2\alpha\sqrt{gh}$. The factor $\frac1{1-\alpha}$ becomes $\frac1\alpha$.

*Uniform points.* The sample has exactly $m$ uniform points, so it is not independent from $f_1$. Draw $N$ points from $f_1$ by first choosing the uniform component with probability $\theta=m/N$. Given that this happens exactly $m$ times, we have our sample, in random order. $m$ is the mode of the binomial law, so its probability is at least $\frac1{N+1}$. Hence $\mathbb E\int e^{Z_g}d\Pi\le N+1$ for our sample. Also the mean of $\sum_i\log(f_1/g)(Y_i)$ is $n\int f\log\frac{f_1}g+m\int\log\frac{f_1}g=N\,K(f_1,g)$. So Lemma 1 holds with $h=f_1$ and $K(\rho,\Pi)+\log(N+1)$ in place of $K(\rho,\Pi)$.

### Step 2. A good tree

Let $h=f_1$, or $h=f$ and $N=n$ if $f\ge c$. Put $\theta=c$ in the second case. So $h$ has bounded variation $V$ and $\theta\le h\le M$ with $M\ge1$. Fix one shift. Extend $h$ by constants to the root. $C$ depends on $\theta$, $M$, $V$ and $\alpha$ only. Fix $0<\delta\le\frac12$ and let $2^I$ be the power of two in $(\frac\delta2N^{1/3},\delta N^{1/3}]$.

By `approx` ([bounded-variation.md](bounded-variation.md), section 4) for every $\varepsilon>0$ and all large $I$ there is a tree with at most $(1+\varepsilon)2^I$ pieces and least squares lines on them with total squared error at most $C\varepsilon4^{-I}$. Change it as follows.

* Nodes of length about $8^{-I}$ that are split become constants, the mean of $h$. This adds at most $MV8^{-I}$ to the error.
* Pieces on which the oscillation of $h$ is more than $\theta/2$ are split until their length is about $8^{-I}$ or their oscillation is at most $\theta/2$. Pieces of the first kind become constants, the others get their own least squares lines. On each level at most $2V/\theta$ nodes have such an oscillation, so this adds at most $CI$ pieces, and an error of at most $C8^{-I}$.

Now each line $p$ has $|p-\bar h|\le\sqrt3\,\mathrm{sd}(h)\le0.87\cdot\frac\theta2$ on its piece, so $p\ge\theta/2$. Since $8^{-I}\ge\delta^{-3}/N$, all pieces with lines have at least four cells, after a change of constants. Take the means over cells of the lines and of $h$. This does not increase the squared distance. Call the result $g_0$ and $h_J$. The data in cells have density $h_J$. $g_0$ has the mass of $h$ on each piece, $g_0\ge\theta/2$, and
$$\int(h_J-g_0)^2\le C(\varepsilon4^{-I}+8^{-I}),\qquad K(h_J,g_0)\le\int\frac{(h_J-g_0)^2}{g_0}\le C(\varepsilon4^{-I}+8^{-I}).\tag{2}$$

*The shift is rounded to a cell,* so it changes with $n$, while `approx` is for a fixed function. This is harmless. A move of the grid by $|s|\le2^{-J}$ changes $h$ in squared norm by at most $V^2/n$. So the error on the same tree at most doubles, plus $2V^2/n$, and $\frac1n=o(4^{-I})$.

### Step 3. The price of the good tree

Let $\rho$ be $\Pi$ restricted to this tree and to numbers $t$ near those of $g_0$, normalized.

*The neighbourhoods.* Let $t_0$ be the number of $g_0$ at a node, and $\eta=\theta/(4M)$. For a line or an ordinary split take $|t-t_0|\le\eta\tau$, $|t|\le1$. Here $1-|t_0|\ge\theta/(2M)$, so $1\pm t$ stays above $\theta/(4M)$. For a split of a node cut off by $0$ or $1$, with left share $s_0$, take the second half of the prior and shares $s$ with $|s-s_0|\le\frac12s_0(1-s_0)N^{-1/2}$.

*The error.* By the chain rule $K(h_J,g)-K(h_J,g_0)$ is a sum over nodes. At a split $g_0$ has the right share, so the term is the mass of the node times a Kullback-Leibler number of two coins. This is at most $Mw\cdot C\tau^2\le C/N$, and also at most $C/N$ at a node that is cut off. At a line it is
$$\int h_J\log\frac{g_0}g\le\int g_0\log\frac{g_0}g+\frac12\int(h_J-g_0)^2+\frac12\int\log^2\frac{g_0}g,$$
over the piece, and the first and last term are at most $Cw\tau^2\le C/N$. So with $D\le C2^I$ pieces
$$\int K(h_J,g)\,d\rho\le C(\varepsilon4^{-I}+8^{-I})+C\,2^I/N .\tag{3}$$

*The prior mass.* The tree has prior probability at least $8^{-D}$. The density of $t$ at $x$ is at least $\{2\tau(1+y)(1+\log(1+y))^2\}^{-1}$ with $y=|x|/\tau$, and it decreases in $|x|$. So a neighbourhood of $t_0$ has $-\log$ probability at most
$$C+3\log(2+|t_0|/\tau).$$
At most $2(J+2)$ nodes are cut off by $0$ or $1$, and each costs at most $C\log N$. For the other nodes $|t_0|\le C\,\mathrm{osc}(h)$ on the node, and the oscillations on one level add up to at most $V$. A node on level $i$ has $w=2^{1-i}$ and $1/\tau\le C\sqrt N2^{-i/2}$. The function $x\mapsto x\log(2+a/x)$ is increasing, and the logarithm is concave.

* Levels $i\le I$: there are at most $2^i$ nodes on level $i$, so the sum is at most $2^i\log(2+C\sqrt N2^{-3i/2})\le2^i\{C+C\log\frac1\delta+C(I-i)\}$. The sum over $i$ is at most $C2^I(1+\log\frac1\delta)$.
* Levels $i>I$: there are at most $C2^I$ nodes in all, and the sum of $|t_0|/\tau$ over them is at most $\sum_{i>I}C\sqrt N2^{-i/2}\le C\sqrt N2^{-I/2}$. By concavity the sum is at most $C2^I\log(2+C\sqrt N2^{-3I/2})\le C2^I(1+\log\frac1\delta)$.

The same holds for the lines. Together
$$K(\rho,\Pi)\le C\,2^I\bigl(1+\log\tfrac1\delta\bigr)+C\log^2N .\tag{4}$$

### Step 4. The end

Insert (3) and (4) into Lemma 1, with the extra $\log(N+1)$. With $\frac\delta2N^{1/3}<2^I\le\delta N^{1/3}$,
$$\limsup_nN^{2/3}\,\mathbb EH^2(\tilde q_\sigma,h_J)\le C\varepsilon\delta^{-2}+C\delta\bigl(1+\log\tfrac1\delta\bigr).$$
$C$ does not depend on $\varepsilon$ and $\delta$. Let $\varepsilon\to0$, then $\delta\to0$. So $\mathbb EH^2(\tilde q_\sigma,h_J)=o(n^{-2/3})$ for each shift, and by convexity for the mean $\tilde q$ over the shifts.

*From $H^2$ to $L^2$.* Let $M_f=\sup f$, and let $\mathcal A$ be the event $M_f\le\widehat B\le3M_f$. A function of bounded variation has one-sided limits. So for large $n$ some bin of length about $n^{-3/4}$ has mean height at least $0.9M_f$, and none has more than $M_f$. A bin has at most about $M_fn^{1/4}$ expected observations, so by Bernstein's inequality $P(\mathcal A^c)\le Cn\,e^{-c\,n^{1/4}}$. (Heights are essential suprema.) On $\mathcal A$ the clipping moves $\tilde q$ towards $f_1$ at each point, and
$$\int(q-f_J)^2\le(1-\theta)^{-2}\,\bigl(2\sqrt{3M_f+1}\bigr)^2H^2(\tilde q,h_J),$$
with $\theta$ replaced by $0$ here if no points were added. Outside of $\mathcal A$ the loss is at most $2\widehat B^2+2M_f^2=O(n^{3/2})$. Finally $\int(f-f_J)^2\le V^2/n$. $\blacksquare$

**The constants.** For $\alpha=0.9$ Lemma 1 has the factors $9$ and $10$, and then comes a factor of about $12M_f$. The theorem needs only that they are finite. So the proof does not explain the good numbers below. The bound also has the largest height as a factor, where the simulation suggests the local one. It is not known here whether the uniform points and the cap are needed. For $\alpha=1$, the usual posterior mean, the factor $\frac1{1-\alpha}$ is infinite and this proof fails.

*Why zeros are harder (heuristic).* If $f$ is a wave of height $A$ with $N$ teeth, $N\le1/A$, the Hellinger risk can be of order $n^{-1/2}$, but the $L^2$ risk has another factor $A$. Lemma 1 sees only the first. The uniform points keep $f_1$ away from zero.

## 3. How the constants were chosen, and shortcuts

**The choice of the numbers.** The probabilities $\frac12,\frac14,\frac14$ and the law of $t$ were fixed before any run. A first run (4 to 40 samples, other seeds, [first_run.csv](../sim/treepilot/first_run.csv)) compared $\alpha=0.5,0.75,1$, one shift and $16$, and trees with and without lines, on all densities below but *wave*. $\alpha=1$ was the best for *jumps*, *box* and for *bump* at $n=10^3$, where a small $\alpha$ was bad. The proof needs $\alpha<1$, so $\alpha=0.9$ was taken. This is a mild use of the test densities. After that run the prior at cut-off nodes got its second half, which the proof needs, and one integral was made more exact. *Wave* was added then, and nothing was changed after the main runs. The price $6$ per number for the best tree is about the best price in the local model ([drop-cuts.md](drop-cuts.md), section 9). The uniform density was not used for tuning, only as a check of false splits (section 4).

**Shortcuts of the program.** A node with at most one observation is a constant. A line needs three observations. The likelihood of a line uses at most $32$ blocks. Integrals use $21$ points, or $13$ points around the maximum for more than $40$ observations. $2^J$ is at most $2^{20}$. The closest histogram has its cuts on a grid of at most $4096$ equal steps, and about as many points that share the variation of $q$ equally. [check.py](../sim/treepilot/check.py) lists all trees in two small examples and computes the same mean from the definition.

## 4. Simulation

Densities on $[0,1]$, up to a constant factor where it says $\propto$:

* *slope*: $\frac12+x$.
* *jumps*: $\propto1+\frac12x+0.9\cdot\mathbf 1_{[0.31,0.64)}$.
* *wave*: $\propto1+\frac12\sin(3\pi x)+0.8\cdot\mathbf 1_{[0.23,0.61)}$.
* *normal*: $N(0.5,0.15^2)$ restricted to $[0,1]$.
* *bump*: $0.95\,(\frac12+x)+0.05\,N(0.4,0.005^2)$.
* *box*: $0.98\,(\frac12+x)+0.02\,U[0.3717,0.3767]$.

The numbers of samples are $400,100,20,8$ for $n=10^3,10^4,10^5,10^6$. All rules see the same samples. Losses are mean values divided by $n^{-2/3}\int(f|f'|)^{2/3}$, where jumps do not count in the integral. The standard error is in brackets. The *best partition* knows $f$ and has its cuts on a fine grid ($4096$ steps, and $16384$ for $n\ge10^5$). *RMG combined* is the penalty of Rozenholc, Mildenberger and Gather, with the better of equal and unequal bins. The search is the one of the R package `histogram` (greedy up to $100$ bins, then the best choice among these cuts), written again in C++, not an exact search. *Kernel* is the rule of [one-rule.md](one-rule.md). *Best tree, shifts* takes the best tree by likelihood with price $6$ per number (in units of $\chi^2$) for each of the $16$ shifts and averages. *Dyadic histogram* is the best tree of constants for one shift, used as the histogram itself.

**Loss of the histogram.**

| $f$ | $n$ | Best partition | Trees | Trees, uniform points | Trees, $\alpha=1$ | Best tree, shifts | Kernel | Dyadic histogram | RMG irregular | RMG combined |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| slope | $10^3$ | 0.16 | 0.20 (0.01) | 0.20 (0.01) | 0.19 (0.01) | 0.19 (0.01) | 0.44 (0.02) | 1.42 (0.03) | 2.19 (0.04) | 1.01 (0.02) |
| slope | $10^4$ | 0.21 | 0.21 (0.01) | 0.21 (0.01) | 0.21 (0.01) | 0.22 (0.01) | 0.39 (0.03) | 1.44 (0.04) | 2.58 (0.06) | 1.05 (0.03) |
| slope | $10^5$ | 0.20 | 0.20 (0.01) | 0.20 (0.01) | 0.20 (0.01) | 0.20 (0.01) | 0.30 (0.03) | 1.41 (0.07) | 2.78 (0.08) | 0.92 (0.04) |
| slope | $10^6$ | 0.24 | 0.25 (0.01) | 0.25 (0.01) | 0.25 (0.01) | 0.25 (0.01) | 0.31 (0.02) | 1.43 (0.07) | 3.40 (0.18) | 0.97 (0.04) |
| jumps | $10^3$ | 0.42 | 3.27 (0.05) | 3.45 (0.06) | 3.07 (0.05) | 3.06 (0.06) | 3.54 (0.06) | 4.71 (0.12) | 2.37 (0.10) | 4.10 (0.08) |
| jumps | $10^4$ | 0.30 | 2.24 (0.06) | 2.33 (0.07) | 2.15 (0.06) | 2.02 (0.06) | 5.06 (0.09) | 2.79 (0.11) | 1.88 (0.08) | 1.92 (0.09) |
| jumps | $10^5$ | 0.20 | 1.19 (0.06) | 1.20 (0.06) | 1.19 (0.07) | 1.14 (0.06) | 6.96 (0.16) | 2.75 (0.07) | 2.78 (0.14) | 2.78 (0.14) |
| jumps | $10^6$ | 0.19 | 0.83 (0.05) | 0.83 (0.05) | 0.84 (0.04) | 0.78 (0.04) | 11.02 (0.24) | 2.01 (0.16) | 2.89 (0.08) | 2.07 (0.10) |
| wave | $10^3$ | 0.26 | 1.56 (0.03) | 1.65 (0.03) | 1.42 (0.02) | 1.59 (0.03) | 1.06 (0.02) | 2.10 (0.02) | 2.20 (0.03) | 1.63 (0.02) |
| wave | $10^4$ | 0.25 | 1.06 (0.03) | 1.11 (0.03) | 0.97 (0.03) | 0.98 (0.03) | 1.40 (0.02) | 2.00 (0.05) | 2.31 (0.04) | 1.55 (0.02) |
| wave | $10^5$ | 0.22 | 0.55 (0.02) | 0.56 (0.02) | 0.55 (0.02) | 0.54 (0.02) | 1.97 (0.04) | 1.71 (0.04) | 2.59 (0.06) | 1.49 (0.08) |
| wave | $10^6$ | 0.28 | 0.51 (0.03) | 0.51 (0.03) | 0.51 (0.03) | 0.50 (0.03) | 3.34 (0.06) | 1.55 (0.05) | 2.85 (0.08) | 0.98 (0.04) |
| normal | $10^3$ | 0.18 | 0.31 (0.01) | 0.31 (0.01) | 0.32 (0.01) | 0.32 (0.01) | 0.35 (0.01) | 1.38 (0.02) | 2.00 (0.02) | 1.11 (0.01) |
| normal | $10^4$ | 0.23 | 0.28 (0.01) | 0.28 (0.01) | 0.29 (0.01) | 0.29 (0.01) | 0.28 (0.01) | 1.38 (0.03) | 2.40 (0.04) | 1.06 (0.02) |
| normal | $10^5$ | 0.26 | 0.32 (0.02) | 0.32 (0.02) | 0.32 (0.02) | 0.32 (0.02) | 0.31 (0.02) | 1.52 (0.06) | 2.77 (0.07) | 1.05 (0.04) |
| normal | $10^6$ | 0.25 | 0.28 (0.01) | 0.28 (0.01) | 0.28 (0.01) | 0.28 (0.01) | 0.28 (0.01) | 1.40 (0.04) | 3.00 (0.08) | 0.97 (0.01) |
| bump | $10^3$ | 0.20 | 0.91 (0.04) | 0.98 (0.04) | 0.78 (0.03) | 0.77 (0.03) | 2.41 (0.02) | 1.22 (0.02) | 1.58 (0.02) | 1.64 (0.03) |
| bump | $10^4$ | 0.22 | 0.41 (0.01) | 0.41 (0.01) | 0.42 (0.01) | 0.41 (0.01) | 1.72 (0.04) | 1.50 (0.03) | 2.30 (0.06) | 2.30 (0.06) |
| bump | $10^5$ | 0.24 | 0.35 (0.02) | 0.35 (0.02) | 0.36 (0.02) | 0.37 (0.02) | 1.25 (0.03) | 1.31 (0.04) | 2.64 (0.09) | 2.64 (0.09) |
| bump | $10^6$ | 0.23 | 0.27 (0.03) | 0.28 (0.03) | 0.28 (0.03) | 0.28 (0.03) | 1.18 (0.02) | 1.40 (0.04) | 3.01 (0.12) | 3.01 (0.12) |
| box | $10^3$ | 0.69 | 7.67 (0.06) | 7.79 (0.06) | 7.14 (0.09) | 7.51 (0.08) | 9.37 (0.10) | 8.62 (0.08) | 4.90 (0.13) | 6.31 (0.14) |
| box | $10^4$ | 0.49 | 2.53 (0.07) | 2.59 (0.08) | 2.46 (0.08) | 2.41 (0.08) | 17.57 (0.12) | 5.67 (0.14) | 3.29 (0.08) | 3.29 (0.08) |
| box | $10^5$ | 0.29 | 1.46 (0.08) | 1.49 (0.08) | 1.42 (0.08) | 1.36 (0.07) | 24.05 (0.29) | 2.77 (0.09) | 3.20 (0.12) | 3.20 (0.12) |
| box | $10^6$ | 0.28 | 1.16 (0.09) | 1.16 (0.10) | 1.14 (0.08) | 1.09 (0.10) | 59.96 (0.87) | 2.96 (0.23) | 3.47 (0.17) | 3.47 (0.17) |

**Ratio of the mean losses to the best partition.**

| $f$ | Trees, $10^3$ | Trees, $10^4$ | Trees, $10^5$ | Trees, $10^6$ | Kernel, $10^3$ | Kernel, $10^4$ | Kernel, $10^5$ | Kernel, $10^6$ | RMG combined, $10^3$ | RMG combined, $10^4$ | RMG combined, $10^5$ | RMG combined, $10^6$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| slope | 1.2 | 1.0 | 1.0 | 1.0 | 2.7 | 1.8 | 1.5 | 1.3 | 6.1 | 5.0 | 4.7 | 4.0 |
| jumps | 7.8 | 7.5 | 6.1 | 4.3 | 8.5 | 17.0 | 35.5 | 56.8 | 9.8 | 6.5 | 14.2 | 10.7 |
| wave | 6.1 | 4.2 | 2.5 | 1.8 | 4.1 | 5.6 | 9.1 | 11.9 | 6.4 | 6.2 | 6.9 | 3.5 |
| normal | 1.7 | 1.2 | 1.2 | 1.1 | 1.9 | 1.3 | 1.2 | 1.1 | 6.1 | 4.7 | 4.1 | 3.9 |
| bump | 4.6 | 1.9 | 1.5 | 1.2 | 12.1 | 7.8 | 5.2 | 5.0 | 8.3 | 10.5 | 11.0 | 12.9 |
| box | 11.1 | 5.1 | 5.0 | 4.1 | 13.6 | 35.6 | 82.9 | 214.9 | 9.2 | 6.7 | 11.0 | 12.4 |

**Loss of the first estimate $q$**, in the same units.

| $f$ | $n$ | Trees | Trees, uniform points | Trees, $\alpha=1$ | Best tree, shifts | Kernel |
|---|---:|---:|---:|---:|---:|---:|
| slope | $10^3$ | 0.10 (0.01) | 0.10 (0.01) | 0.10 (0.01) | 0.09 (0.01) | 0.38 (0.02) |
| slope | $10^4$ | 0.04 (0.01) | 0.04 (0.01) | 0.04 (0.01) | 0.04 (0.01) | 0.33 (0.03) |
| slope | $10^5$ | 0.02 (0.01) | 0.02 (0.01) | 0.02 (0.01) | 0.03 (0.01) | 0.24 (0.03) |
| slope | $10^6$ | 0.03 (0.01) | 0.03 (0.01) | 0.03 (0.01) | 0.03 (0.01) | 0.20 (0.01) |
| jumps | $10^3$ | 2.94 (0.05) | 3.07 (0.06) | 2.81 (0.05) | 2.77 (0.05) | 3.18 (0.06) |
| jumps | $10^4$ | 2.18 (0.06) | 2.30 (0.07) | 2.11 (0.06) | 1.94 (0.06) | 4.53 (0.08) |
| jumps | $10^5$ | 1.18 (0.06) | 1.22 (0.06) | 1.16 (0.06) | 1.09 (0.05) | 6.07 (0.12) |
| jumps | $10^6$ | 0.74 (0.04) | 0.76 (0.05) | 0.73 (0.04) | 0.66 (0.04) | 9.34 (0.12) |
| wave | $10^3$ | 1.30 (0.02) | 1.35 (0.02) | 1.20 (0.02) | 1.38 (0.03) | 0.94 (0.01) |
| wave | $10^4$ | 1.00 (0.03) | 1.05 (0.03) | 0.94 (0.03) | 0.91 (0.03) | 1.25 (0.02) |
| wave | $10^5$ | 0.47 (0.02) | 0.49 (0.02) | 0.47 (0.02) | 0.45 (0.02) | 1.73 (0.04) |
| wave | $10^6$ | 0.38 (0.02) | 0.40 (0.03) | 0.38 (0.02) | 0.37 (0.02) | 2.79 (0.05) |
| normal | $10^3$ | 0.25 (0.01) | 0.26 (0.01) | 0.26 (0.01) | 0.23 (0.01) | 0.32 (0.01) |
| normal | $10^4$ | 0.18 (0.01) | 0.19 (0.01) | 0.18 (0.01) | 0.18 (0.01) | 0.23 (0.01) |
| normal | $10^5$ | 0.17 (0.02) | 0.18 (0.02) | 0.18 (0.02) | 0.19 (0.01) | 0.18 (0.02) |
| normal | $10^6$ | 0.09 (0.01) | 0.09 (0.01) | 0.09 (0.01) | 0.10 (0.01) | 0.11 (0.01) |
| bump | $10^3$ | 0.89 (0.03) | 0.93 (0.03) | 0.80 (0.02) | 0.69 (0.03) | 2.09 (0.02) |
| bump | $10^4$ | 0.39 (0.02) | 0.40 (0.02) | 0.40 (0.02) | 0.35 (0.01) | 1.88 (0.03) |
| bump | $10^5$ | 0.24 (0.02) | 0.25 (0.02) | 0.25 (0.02) | 0.26 (0.02) | 1.33 (0.04) |
| bump | $10^6$ | 0.14 (0.02) | 0.15 (0.02) | 0.14 (0.02) | 0.15 (0.03) | 1.06 (0.03) |
| box | $10^3$ | 6.51 (0.11) | 6.68 (0.10) | 5.80 (0.12) | 6.72 (0.11) | 8.85 (0.06) |
| box | $10^4$ | 2.48 (0.09) | 2.55 (0.09) | 2.42 (0.08) | 2.19 (0.07) | 14.40 (0.10) |
| box | $10^5$ | 1.29 (0.07) | 1.34 (0.07) | 1.26 (0.07) | 1.11 (0.06) | 20.58 (0.19) |
| box | $10^6$ | 0.90 (0.08) | 0.92 (0.08) | 0.90 (0.08) | 0.81 (0.08) | 43.81 (0.15) |

**The uniform density.** The best rule has one bin and loss $0$. The table has $n$ times the loss of the histogram. One false split costs about $1$ or more.

| $n$ | Trees | Trees, uniform points | Trees, $\alpha=1$ | Best tree, shifts | Kernel | Dyadic histogram | RMG irregular | RMG combined |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^3$ | 0.083 (0.015) | 0.102 (0.026) | 0.132 (0.028) | 0.059 (0.030) | 1.725 (0.216) | 0.017 (0.017) | 0.256 (0.131) | 0.897 (0.165) |
| $10^4$ | 0.053 (0.010) | 0.071 (0.019) | 0.079 (0.017) | 0.006 (0.003) | 2.737 (0.673) | 0.000 (0.000) | 0.000 (0.000) | 0.901 (0.298) |
| $10^5$ | 0.062 (0.048) | 0.071 (0.048) | 0.082 (0.066) | 0.003 (0.002) | 0.326 (0.200) | 0.000 (0.000) | 0.000 (0.000) | 0.736 (0.593) |
| $10^6$ | 0.049 (0.040) | 0.034 (0.024) | 0.056 (0.043) | 0.000 (0.000) | 1.054 (0.771) | 0.000 (0.000) | 0.000 (0.000) | 0.952 (0.952) |

**What the tables show.**

* For *slope*, *normal* and *bump* the rule is within a factor $1.5$ of the best partition from $n=10^5$ on, and for *slope* and *normal* within $1.7$ already at $10^3$. Slope is a line, so the model is exactly right there. This is an easy case.
* Jumps are still expensive. With two jumps the ratio is $7.8$ at $10^3$ and $4.3$ at $10^6$. In units of $1/n$ the excess loss is about $13,20,22,30$ for the four $n$. This looks like a cost of order $\frac{\log n}n$ per jump, so the ratio should go to $1$ about like $1+c\,n^{-1/3}\log n$. That is a guess from four numbers.
* RMG is better at $n=10^3$ for *jumps* (irregular: $2.37$ against $3.27$) and *box* ($4.90$ against $7.67$), and at $10^4$ for *jumps* ($1.88$ against $2.24$). The kernel rule is better for *wave* at $10^3$. In all other cases of the first table the tree rule is better than RMG. On the uniform density RMG irregular gives exactly one bin from $n=10^4$ on, and the tree rule only nearly.
* The kernel rule gets worse with $n$ at jumps. The tree rule does not.
* Weights and selection are about equally good, once there are shifts. In the first run the shifts gave most of the gain over one tree, and lines helped where $f$ is smooth. $4$ shifts are worse than $16$, by up to about $25\%$, and $64$ are hardly better ([numerics.csv](../sim/treepilot/numerics.csv)).
* The uniform points of the safe version cost at most $8\%$. The cap was never active in $1224$ samples.
* $256$ blocks in place of $32$ for the likelihood of a line change the loss by less than $4\%$, within the noise of the few samples.

**Recommendation.** The tree average with $\alpha=0.9$ and $16$ shifts, and then the closest histogram. It has no part that depends on a scale or a height, needs one sample, and has the theorem, with the cap and, if $f$ may have zeros, the uniform points. The average of best trees with price $6$ is as good here and simpler, but has no proof here. On one core the first estimate takes about $0.01$, $0.15$, $1.4$ and $10$ seconds for $n=10^3,\dots,10^6$, and the closest histogram less than $0.1$ seconds.

**Not tried.** A kernel with a local bandwidth (Lepski), a mixture of kernel and trees by hold-out, and averages over scales other than powers of two.

## 5. What is open, and the weakest points

* *Nobody has checked the proof.* The steps with the most details are the change of the tree and the price of the numbers $t$ (steps 2 and 3). `approx` and `near_sharp` are in Lean, the rest is not.
* *The theorem is asymptotic.* It has no rate, is not uniform in $f$, and its constants are far from the simulation.
* *Program and theorem differ.* The program has the shortcuts of section 3, and the main column has no cap. The column with uniform points draws them once.
* *Few samples at $n=10^6$* (eight), and six densities. The jumps are few. Many jumps were not tried.
* *The jump cost.* For $n\le10^6$ a rule that finds a jump at any observation and not only by halving could be better. RMG shows this at $10^3$.
* *Is $\alpha=1$ covered, and are the uniform points needed?* The proof does not say. Both make no visible difference in the simulation, apart from small $n$.
* *The line.* Everything here is on $[0,1]$. For densities on $\mathbb R$ the heights must be treated on each interval, as in [bounded-variation.md](bounded-variation.md).
