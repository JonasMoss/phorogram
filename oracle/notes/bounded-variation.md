# One rule for every density of bounded variation

*By an AI agent. Sections 1 to 5 are in Lean ([LineMain](../lean/JumpRisk/LineMain.lean), [Main](../lean/JumpRisk/Main.lean)). Check with `lake env lean oracle/lean/JumpRiskCheck.lean`. Section 6 is not in Lean. The literature was not checked, and nothing is claimed to be new. It replaces two older notes, jumps-rule.md and jumps-line.md, last in commit 2656acf.*

One histogram rule has the oracle's limit for every density of bounded variation on $\mathbb R$. It is the histogram closest to a first estimate, as in earlier rules. The first estimate consists of lines on dyadic trees, so its pieces can get short at a jump.

## 1. The theorem

$X_1,\dots,X_n$ are independent with density $f$ on $\mathbb R$, and $f$ has bounded variation. $f'$ is the derivative, which exists almost everywhere. Jumps and singular parts do not enter it. A *fit* is a histogram with finitely many disjoint bounded bins $I=[l,r)$ that contain all observations. Its height is $N_I/(n|I|)$ on $I$, and $0$ outside of the bins. $L(H)=\int(H-f)^2$, and $L_*$ is the infimum of $L$ over all fits.

> **Theorem.** Let $f$ be any density of bounded variation on $\mathbb R$.
>
> 1. *The oracle* (`lineOracleLimit`). $\int(f|f'|)^{2/3}<\infty$ and $n^{2/3}\,\mathbb EL_*\to C\int(f|f'|)^{2/3}$.
> 2. *The rule* (`lineOneRule`). One rule $\widehat H$, computed from the sample and the same for all $f$, has $n^{2/3}\,\mathbb EL(\widehat H)\to C\int(f|f'|)^{2/3}$.

$C\approx0.22$ is the oracle's constant of [the paper](../note/histograms.tex) (`sharpC`). Since $L(\widehat H)\ge L_*$, the two parts give $n^{2/3}\,\mathbb E\{L(\widehat H)-L_*\}\to0$.

**Other intervals.**

* $[0,\infty)$, with bins in $[0,\infty)$: `halfOracleLimit`, `halfOneRule`. Set $f=0$ on the negative side. This is a density of bounded variation on $\mathbb R$, with a jump at $0$.
* $[0,1]$, with partitions of $[0,1)$: `oracleLimit`, `oneRule`. The first estimate is the one for the line (`onePilot`).
* $[a,b]$: a density on $[a,b]$ is a density on $\mathbb R$, so the theorem applies as it stands. If the bins must stay in $[a,b)$, scale to $[0,1]$. This case has no Lean theorem of its own.

**What it covers.** Any number of jumps, singular parts, zeros, flat pieces, an unknown support, and any tails. For step densities the limit is $0$.

**What it does not cover.** Poles, since bounded variation implies $\sup f<\infty$. Nothing is uniform in $f$. *It is not a practical rule:* the constants are far too large, and a related rule was poor up to $n=10^6$ in a simulation (section 6).

## 2. The rule

Let $m=\lfloor n/3\rfloor$ and $s=\lfloor\log_2m\rfloor+1$, so $m<2^s$. The first three blocks of $m$ observations are three independent samples: one for the lines, one for the tree, one for the height. At most two observations are left out here. $\widehat{\mathbb E}_i$ is the mean over sample $i$.

Steps 1 to 4 are done on each interval $(k,k+1]$, $k\in\mathbb Z$, moved to $(0,1]$.

1. *Trees.* Cut $(0,1]$ into halves, some of the halves into halves, and so on, at most $m$ times in a row. This gives a tree $T$ with $|T|$ pieces.
2. *Lines.* For a tree $T$ and a height $B$ let $g_{T,B}$ be the least squares line of sample 1 on each piece, clipped to $[0,B]$. On the piece $(a,a+w]$ with midpoint $c$, and with $\widehat{\mathbb E}_1$ taken over this piece only, the line is $\frac1w\widehat{\mathbb E}_1[1]+\frac{12}{w^3}\widehat{\mathbb E}_1[X-c]\,(x-c)$.
3. *Choice of the tree.* For each $B$ take the tree that minimizes
$$\int g_{T,B}^2-2\,\widehat{\mathbb E}_2\,g_{T,B}+\frac{32B}m|T| .$$
Call the result $g_B$.
4. *Choice of the height.* Among the $2s+2$ heights $B\in\{0\}\cup\{2^i/2^s:1\le i\le2s+1\}$ take the one that minimizes
$$\int g_B^2-2\,\widehat{\mathbb E}_3\,g_B+\frac{32B}ms .$$
This is the first estimate $q$ on $(k,k+1]$.
5. *Histogram.* $\widehat H$ is a fit of the **full** sample for which $\|\widehat H-q\|^2$ is within $\frac1{n+1}$ of the infimum over all fits.

If sample 1 has no observation in $(k,k+1]$, then $q=0$ there. For $[0,\infty)$ and $[0,1]$ the infimum in step 5 is over the fits allowed there, with the same $q$. In Lean the choice is measurable (`exists_measurable_fit`).

*Why three samples.* If $B$ is too small, the price $32B/m$ does not pay for the up to $4^L$ trees with $L$ pieces. So the height is chosen separately. Splitting costs nothing in the limit, since the histogram uses all observations.

## 3. Proof of the oracle's limit

The loss of a fit is a sum over its bins of a bias $\int_I(f-\bar f_I)^2$ and a noise $\Gamma(I)^2/|I|$, where $\Gamma$ is the empirical law minus the true one, plus $\int f^2$ outside of the bins. For a fixed bin, $n$ times the mean noise is at most $p_I/|I|\le M$, where $p_I$ is its mass and $M=\sup f$. The *cost* of a fit is its mean loss.

**On $[0,1]$, upper bound** (`mid_upper`). Cut $[0,1)$ into $N=\lceil n^{1/3}/T\rceil$ equal blocks $J$. $V(J)$ is the variation on $J$. Let $\delta>0$. Each block gets the better of two kinds of partition.

* *Mesh.* The best partition on a mesh of $Tk$ cells. Let $E_J$ be $n$ times its mean loss.
* *Cuts by variation* (`cut_fits`). At most $1+V(J)/\tau$ bins on which $f$ varies by at most $\tau=M/(T\delta N)$. Then $n$ times the cost is at most $T\kappa+T\delta N\,V(J)$ with $\kappa=(M/\delta)^2+M$.

So $n$ times the cost of a block is at most $\min(E_J,T\kappa)+T\delta N\,V(J)$. The second terms add up to at most $T\delta N$ times the variation of $f$, where $TN\approx n^{1/3}$. At a point $x$ of differentiability $E_J$ tends to the risk of a Gaussian model with slope $|f'(x)|$ and noise $f(x)$ (`block_limit`). The cut-off allows dominated convergence. Then let $T=k\to\infty$, where the model risk per length tends to $C(f|f'|)^{2/3}$, and $\delta\to0$.

**On $[0,1]$, lower bound** (`good_compare`, `good_mean`, `lower_on`). A block is *good* if $f$ is within $\theta/N$ of a line with slope at most $R$ there. On a good block the best mesh partition is as good as any partition, up to a factor close to $1$ and small errors. Drop the other blocks, since losses are not negative. At almost every $x$ with $|f'(x)|\le R$ the block of $x$ is good for large $n$. $C$ is defined as an infimum over the model risks, so each model risk is at least the constant. Finally let $R\to\infty$.

**On the line.** An affine map takes a window to a part of $[0,1]$. The mass on each side of the window is spread evenly over the rest of $[0,1]$ (`emb`, `move`). The counts in the window stay the same. So the lower bound holds for every window, and the upper bound inside a large one.

*Tails* (`block_fits`, `chain_fits`). Cut the outside of the window into blocks of length $h=n^{-1/3}$. Let a block have mass $p$ and variation $w$. If $w\le h$, use one bin. Then $n\cdot$cost $\le nhw^2+p/h\le n^{1/3}(w+p)$. If $w>h$, use at most $1+w/h$ bins with variation at most $h$ each. The bias part is at most $nh^3=1\le n^{1/3}w$, and the noise at most $M(1+w/h)\le2Mn^{1/3}w$. In both cases
$$n\cdot\text{cost}\le n^{1/3}\{p+(1+2M)w\}.$$
This is additive over any number of blocks, and little mass and variation are left far out (`small_tails`).

*The half-line* has the lower bound of the line. For the upper bound the window starts at $0$. *The integral is finite*, since $(f|f'|)^{2/3}\le f^2+|f'|$.

## 4. Proof for the first estimate

> **Proposition** (`lineOnePilot`). $n^{2/3}\,\mathbb E\int(q-f)^2\to0$ for every density $f$ of bounded variation on $\mathbb R$.

**Trees approximate $f$** (`approx`). *For $f$ of bounded variation on $[0,1]$ and $\varepsilon>0$ there are, for all large $J$, a tree with at most $(1+\varepsilon)2^J$ pieces and lines on them with total squared error at most $\varepsilon4^{-J}$.*

Let $h=2^{-J}$. If a block of length $h$ contains a point near which $f$ is within $\omega|y-x|$ of a line, up to distance $h$, use one line. The squared error is at most $\omega^2h^3$. Otherwise halve the block $r$ times, and then go on until each piece has error at most $h^3$. If $f$ has variation $v$ on the block, this takes at most $2^r+4v\,2^{-r/2}/h$ pieces (`rounds_exists`). The blocks of the second kind have total length $\lambda_J\to0$, as $f$ is differentiable almost everywhere. So the number of extra pieces is at most $2^J(2^r\lambda_J+4V2^{-r/2})$, where $V$ is the variation of $f$. Take $\omega$ small, then $r$ large, then $J$ large. The bound is additive in length and variation, so in Lean it is an induction over the halves (`glue`).

**Counting trees** (`sum_leaves_le`). $\sum_Tz^{|T|}\le2z$ for $0\le z\le\frac14$, over all trees of any bounded depth. So a price per piece pays for the number of trees.

**Selection** (`select_risk`). Let $g_j$ be fixed functions on $(0,1]$ with values in $[0,B_j]$, with prices $c_j$, and $0\le f\le M$. Let a sample of size $m$ select the $g_j$ that minimizes $\int g_j^2-2\widehat{\mathbb E}g_j+c_j$. Then for every $i$ and all $D_j\ge\max(B_j,B_i,M)$, $D_j>0$,
$$\mathbb E\|g_{\rm sel}-f\|^2\le3\|g_i-f\|^2+2c_i+\sum_j\frac{32D_j}m\,e^{-mc_j/(16D_j)} .$$

*Proof.* Let $\Gamma=\widehat{\mathbb E}-\mathbb E$ and
$$W_j=2\Gamma(g_j-g_i)-\tfrac12\|g_j-f\|^2-\tfrac12\|g_i-f\|^2-c_j .$$
The choice gives $\|g_{\rm sel}-f\|^2\le3\|g_i-f\|^2+2c_i+2W_{\rm sel}$. Put $\varphi=(g_j-g_i)/(8D_j)$, so $|\varphi|\le\frac12$. From $e^v\le1+v+v^2$ for $|v|\le1$ we get $\mathbb E\exp\sum_l\{\varphi(X_l)-\mathbb E\varphi\}\le\exp(m\,\mathbb E\varphi^2)$ (`exp_moment`), and $\mathbb E\varphi^2\le(\|g_j-f\|^2+\|g_i-f\|^2)/(32D_j)$. So $\mathbb E\exp(mW_j/(16D_j))\le e^{-mc_j/(16D_j)}$. Now use $2W_j\le\frac{32D_j}me^{mW_j/(16D_j)}$ and sum over $j$. $\square$

**One interval** (`piece_risk`). Let $0<M\le2^s$, let $f\le M$ on the interval, and let $\mu$ be its mass, $\mu\le M$. Suppose that some lines on some tree with $L$ pieces have squared error $e$. Then the risk on this interval is at most
$$800\,\Bigl\{e+(L+s)\frac Mm\Bigr\}.$$

* *Lines.* The least squares lines on this tree have mean error at most $e+2ML/m$ (`fit_risk`). Clipping to $[0,B]$ with $B\ge M$ does not increase it.
* *Tree.* Selection with $D_j=B\ge M$ and $c=32BL/m$. A tree with $L$ pieces contributes $e^{-2L}$, and $e^{-2}\le\frac14$. The risk is at most $3e+86BL/m$ (`est_risk`).
* *A good height.* If $M2^s\ge1$, some $B$ on the list has $M\le B\le2M$. If not, take $B=0$, since $\int f^2\le M^2\le M/m$. So some height $B\le2M$ has risk at most $3e+172ML/m$ (`exists_height`).
* *Height.* The same lemma once more, with $D_B=\max(B,2M)$ and $c=32Bs/m$. Heights $B\le2M$ cost at most $64M/m$ each. Larger ones have the factor $e^{-2s}\le4^{-s}$. As $B\le2\cdot2^s$, they cost at most $64/m^2$ each, and only if sample 1 has an observation in the interval. The probability of this is at most $m\mu$. So each height costs at most $\frac{64}m(M+\mu)\le128M/m$.

**All intervals.** Let $v$ be the variation function of $f$, $U=v+\arctan$, $F_0=\sup|U|$, and
$$M_k=\int_k^{k+1}f+U(k+1)-U(k).$$
The arctan makes $M_k>0$. Then $f\le M_k$ on $[k,k+1]$, $M_k\le F=1+2F_0$ and $\sum_kM_k<\infty$. Let $R_k$ be the risk on $(k,k+1]$.

* *Fixed $k$* (`rate_zero`). Use `approx` with about $\varrho m^{1/3}$ pieces. As $s=o(m^{1/3})$, $\limsup m^{2/3}R_k$ is at most a constant times $M_k\varrho$. Let $\varrho\to0$.
* *A bound for all $k$* (`rate_bound`). Halve about $\log_2m^{1/3}$ times, then cut until each piece has error at most $M_k/m$. This takes at most $(5+4F)m^{1/3}$ pieces, so $m^{2/3}R_k\le800(11+8F)M_k$ for all $m\ge m_0$, where $m_0$ depends on $F$ only.

The bounds are summable. By dominated convergence $m^{2/3}\sum_kR_k\to0$. For $m\ge1$, $n\le8m$, so $n^{2/3}\le4m^{2/3}$. $\blacksquare$

## 5. From the first estimate to the histogram

Let $H$ be any fit (`knot_sharp`, `near_sharp`). $\|\widehat H-q\|^2\le\|H-q\|^2+\frac1{n+1}$ gives
$$\|\widehat H-f\|\le\|H-f\|+2\|q-f\|+(n+1)^{-1/2}.$$
Take the infimum over $H$, square, and take means. $\mathbb E\|q-f\|^2$ and $\frac1{n+1}$ are $o(n^{-2/3})$, so $\limsup n^{2/3}\,\mathbb EL(\widehat H)\le\lim n^{2/3}\,\mathbb EL_*$. The other direction is $L(\widehat H)\ge L_*$. For $[0,\infty)$ the integral of $q$ over the negative side adds the same constant to every fit. $\blacksquare$

## 6. Not in Lean

**Edges on a grid** (written proof for $[0,1)$). Let the edges be multiples of $1/G_n$ with $n^{-2/3}G_n\to\infty$, for example $G_n=n$. Both limits stay true, and step 5 becomes a shortest path. The lower bound is clear, since there are fewer partitions. For the upper bound move each edge to the nearest multiple. The bound $M/n$ for the noise of a bin stays. The bias becomes at most twice as large, plus $O(V^2/G_n)=o(n^{-2/3})$. The limits for the mesh stay the same.

**A smaller price** (sketch, new for this rule). Do step 3 with $\kappa$ in place of $32$, for each $\kappa$ in a finite list with one $\kappa\ge32$. Let sample 3 choose the pair $(B,\kappa)$, with the price of step 4. The theorem holds with other constants: the selection lemma allows any candidates in $[0,B]$, and their number grows by a fixed factor only.

**Finitely many jumps, without trees** (sketch). Take fixed breaks at the multiples of $1/k$ and at most $\log n$ free breaks on $\{i/n\}$. The choice costs $O(M\log^2n/n)$ and needs no price.

**Rules without a first estimate fail at a jump** (written proof). Let $f$ have bounded variation on $[0,1]$ and a jump $\Delta\ne0$ at $\theta\in(0,1)$, and $K=K_n\to\infty$ with $K\le C_0n^{1/3}$.

> **Proposition.** Let $\widehat H$ minimize, up to $o(1/K)$, one of these criteria.
>
> * (a) $\|h-P_{\hat m}h\|^2-\frac1\Lambda\|h\|^2$, where $P_m$ projects on the first cosines up to $\cos\pi mx$, and $1\le\hat m\le K$, $\Lambda\ge2$ may depend on the sample. The bins may have a bound $\hat w\ge c_0/K$ on their length.
> * (b) $\|h-\Pi_{\hat k}h\|^2$, where $\Pi_k$ projects on functions that are affine on $k$ equal blocks. The edges lie on a grid of mesh $o(1/K)$, with forced edges at the multiples of $1/\hat d$. $\hat k<\hat d\le K$ are powers of two and may depend on the sample, $K$ is a power of two, and $\theta$ has distance at least $c_1/K$ from the multiples of $1/K$.
>
> Then, along all $n$ with these properties, $\Pr\{\|\widehat H-f\|^2\ge\varepsilon/K\}\to1$ for some $\varepsilon>0$, so $n^{2/3}\,\mathbb E\|\widehat H-f\|^2\to\infty$.

(a) contains the rules of Theorems 1 to 5 in [penalized-sharp.md](penalized-sharp.md), (b) the rule of [intrinsic-histogram.md](intrinsic-histogram.md). *The reason:* the smooth part of $h$ has no jump, so $h$ minus its smooth part jumps by $\Delta$ at $\theta$. A narrow bin across the jump, with the middle height, lowers this residual. Let $s=c/K$ with small $c$, $e=\frac\Delta2(\mathbf 1_{[\theta-s,\theta)}-\mathbf 1_{[\theta,\theta+s)})$, $Q$ the identity minus the projection, and $\lambda=1/\Lambda$ or $0$. Then
$$2\langle Qf,e\rangle+(1-\lambda)\|e\|^2-2\lambda\langle f,e\rangle\le-\tfrac18\Delta^2s .$$
If $L(\widehat H)\le\varepsilon/K$, then the wrong bin at $\theta$ would lower the criterion by order $1/K$. The full proof is in [bounded-variation-proofs.md](bounded-variation-proofs.md).

**One price for the whole line fails** (written proof: [bounded-variation-proofs.md](bounded-variation-proofs.md)). Use the same height $B\ge\sup f$ on every $(k,k+1]$, and two halves of the sample. Then there is a continuous density of bounded variation on $[0,\infty)$ with $\mathbb E\|q-f\|^2\ge c\,n^{-2/3}\log n$ along a sequence. For $r_i=2^i$ and $2^{r_{i-1}}\le k<2^{r_i}$ it is a triangular wave on $[k,k+1]$ with height $2^{-r_i}/\sqrt k$ and $\lceil96\cdot2^{r_i}/k\rceil$ teeth, and $n_i=2^{3r_i}$. *The reason:* one price gives a cost of order $(MV_k)^{2/3}n^{-2/3}$, where $V_k$ is the variation on the interval, and $\sum V_k^{2/3}$ can be infinite. With local heights it is $(M_kV_k)^{2/3}n^{-2/3}$, which is summable.

**Simulation.** *It used an older version of the rule*, with the height taken from a histogram and the smaller price above. The program was not kept. $f$ on $[0,1]$ has two jumps. The entries are mean losses divided by the oracle's. *Kernel* is the histogram closest to a kernel estimate, with the best of seven bandwidths for the known $f$.

| $n$ | Samples | Tree (SE) | Kernel |
|---:|---:|---:|---:|
| $10^3$ | 60 | 19.0 (0.6) | 8.6 |
| $10^4$ | 40 | 18.0 (2.0) | 14.0 |
| $10^5$ | 20 | 11.7 (0.8) | 22.4 |
| $10^6$ | 12 | 4.7 (0.6) | 36.7 |
| $10^7$ | 12 | 1.9 (0.1) | |
| $10^8$ | 8 | 1.4 (0.05) | |

**Open.**

* A first estimate for jumps that is good for $n=10^3$ to $10^6$. Ideas: averages over shifts of the dyadic grid, splines with a few free breaks, intervals with a length chosen from the sample. The theorem stays true if the risk is $o(n^{-2/3})$.
* A rule without a first estimate that works with jumps.
* Poles, and bounded variation on each interval only. Section 4 uses mainly $\sum M_k<\infty$.
* Convergence almost surely, the number of bins, and rates.

## 7. Weakest points, and who read what

* *Sections 1 to 5.* Lean checks the proofs. What is left to check is that the definitions say what section 1 says: `LineBV`, `LineFit`, `lineOracle`, `lineLimit`, `sharpC` and the statements in [LineStatements](../lean/JumpRisk/LineStatements.lean) and [LineRule](../lean/JumpRisk/LineRule.lean). This text is a summary and was not refereed.
* *Section 6.* In the proposition on rules without a first estimate the most delicate step is the uniform bound for short bins. A second AI agent checked only the displayed inequality there. It also checked an earlier proof of the theorem on $[0,1)$, with the grid, line by line and found no error. Nobody has checked the counterexample with one price or the two sketches.
* No human reading of this note or the two old ones is known to me.
