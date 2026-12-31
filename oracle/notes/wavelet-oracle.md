# What a fixed Haar oracle loses

See [the information threshold theorem](information-theorem.md) for the main statement, proof dependencies and open questions.

Working proof and literature map. The argument below is a mathematical draft, not a claim of priority. The bound is now a case of [`translated_haar`](../lean/HaarRisk/TranslatedHaar.lean) in Lean, which allows the best shift of the grid. The upper bound $C<0.621$ is superseded by [the constant](../entries/oracle-loss.md#1-the-least-loss). The normalization is that of [the manuscript](../note/histograms.tex), equations labelled loss and brownian. Take iid observations on [0,1] and a density $f\in H^1[0,1]$. Write $J=\int |ff'|^{2/3}$.

## Two freedoms

For a binary split of $I$ into adjacent intervals $L,R$, set
$\psi=\sqrt{|L||R|/|I|}(1_L/|L|-1_R/|R|)$.
Every finite interval partition can be built by such splits. Its empirical histogram equals 1 plus the sum over internal nodes of $(P_n\psi)\psi$, by orthogonal projection on the leaf space. Conversely keeping an ancestor-closed set of splits gives the empirical histogram on the resulting leaves. Different split orders may describe the very same fit.

The decrease in squared distance to any target $q$ is
$g=2(P_n\psi)\langle q,\psi\rangle-(P_n\psi)^2$. Within a prescribed tree the best total improvement satisfies
$V_I=\max(0,g_I+V_L+V_R)$, with zero at terminal nodes. A negative parent can pay for access to profitable children. Allowing a choice of split adds a maximum over split points. For all interval partitions, additive leaf costs allow the cheaper prefix dynamic program.

This separates two freedoms. One can choose which coefficients to keep, and one can choose the basis itself. Even giving the first freedom to an oracle without any ancestry constraint leaves a strict gap.

## Proposition

Let $R_n^H$ be the expectation of the samplewise infimum of squared error over all finite subsets of the standard dyadic Haar basis, retaining each selected coefficient at its empirical value and the constant at 1. Allow signed functions. Then

$$
\liminf_n n^{2/3}R_n^H \ \ge\
K\,\mathbb E|Z|^{4/3}J
\ \simeq\ 0.68586 J,\qquad K=3/(2\sqrt[3]6),\quad Z\sim N(0,1).
$$

The manuscript's unrestricted Brownian constant satisfies $C<0.621$. Hence wherever the unrestricted risk limit $CJ$ applies and $J>0$, even this enlarged fixed-basis class cannot attain it. This includes the usual dyadic histogram oracle as a restricted case. The decimal 0.68586 approximates a lower bound, not a fitted limiting constant. The argument says nothing against coefficient shrinkage, multiple bases, or wavelets as pilots.

### Fixed basis lower bound

Parseval gives exactly $\sum_I E\min\{\beta_I^2,[(P_n-P)\psi_I]^2\}$ for the risk, with $\beta_I=P\psi_I$. Truncating at finite depth and letting depth grow costs at most the remaining true energy. No independence between coefficients is needed.

Take a subsequence attaining the liminf and a further subsequence on which $n^{1/3}2^{-\lfloor\log_2(n)/3\rfloor}\to r\in[1,2]$. At level $\lfloor\log_2(n)/3\rfloor+j$, let $I$ be the cell containing $x$, $h=|I|$, $t=r2^{-j}$. At almost every $x$ with $f(x)>0$, differentiability gives
$\beta_I=-f'(x)h^{3/2}/4+o(h^{3/2})$.
The variance of $\psi_I(X)$ tends to $f(x)$ and $|\psi_I|/\sqrt n\to0$ uniformly at this level. The triangular-array CLT applies. Multiplying the expected minimum by $n$ gives the limit
$E\min\{f'(x)^2 t^3/16,f(x)Z^2\}$ by bounded truncation.

Write each level sum as an integral with factor $1/h$. Fatou over $x$ and $j\in\mathbb Z$ (absent levels contribute zero) gives the lower bound
$$
\int E\sum_{t\in r2^\mathbb Z}
\min\{A t^2/16,B/t\}\,dx,\quad
A=f'(x)^2,\quad B=f(x)Z^2 .
$$
Using one common $Z$ here is just linearity of expectation. For $AB>0$ let $u$ be the largest lattice point with $Au^3\le16B$. Summing the two geometric tails gives exactly
$$
Au^2/12+B/u\ \ge\ K A^{1/3}B^{2/3}.
$$
Zero cases are immediate. Integrate to conclude.

### A movable split beats the bound

On a Brownian block of length $T=5/2$, choose the zero closest to $1/2$ of the normalized bridge $W(Ts)-sW(T)$, breaking ties to the left. Call its position $U$ and leave the block whole if it is an endpoint. The two increments are proportional to length. Their total noise cost is exactly $W(T)^2/T$, just as for the unsplit block. Thus
$$
C\le 1/T+T^2(1/12-E[U(1-U)]/4).
$$
For $0<a<1/2$ the chance that $U\in[a,1-a]$ is
$1-(2/\pi)\arcsin(a/(1-a))$.
Indeed a standard bridge has the law of $(1-s)B(s/(1-s))$ for Brownian motion $B$. Apply the last-zero arcsine law up to $(1-a)/a$. For $a=0.1,0.2,0.3,0.4$ the probabilities exceed $0.92,0.83,0.71,0.53$ respectively (check by $\sin y\ge y-y^3/6$ at $y=(1-p)\pi/2$ for each stated lower bound $p$). Weight by the successive increments $0.09,0.07,0.05,0.03$ of $a(1-a)$. Thus $E[U(1-U)]>0.1923$, giving $C<0.621$. For a coarse rigorous comparison, $E|Z|^{4/3}=2^{2/3}\Gamma(7/6)/\sqrt\pi$ and $\Gamma(13/6)\ge1$ by Jensen on a unit exponential, so the Haar bound's multiplier exceeds 0.633.

This is an oracle construction in the Brownian limit. It motivates searching for splits where empirical and pilot conditional mass contrasts agree. It does not give an implementable algorithm with the same guarantee.

## Literature map

These are reading leads from established results and the [project's earlier page-level review](../../literature/irregular-count/README.md). External full texts were inaccessible during this pass. Check originals before making priority claims.

* Donoho and Johnstone (1994), *Ideal spatial adaptation by wavelet shrinkage*. Compare ideal coordinate selection in a Gaussian sequence with our realized minimum. Even for one coefficient $\min(\beta^2,E\epsilon^2)$ and $E\min(\beta^2,\epsilon^2)$ differ.
* Donoho, Johnstone, Kerkyacharian and Picard (1996), *Density estimation by wavelet thresholding*. Direct iid density setting and adaptive function-class risk. Thresholded reconstructions need not be empirical histograms.
* Coifman and Wickerhauser (1992), *Entropy-based algorithms for best basis selection*, and Donoho (1997), *CART and best-ortho-basis*. Additive costs and optimal tree search. Distinguish a prescribed hierarchy from all interval cuts.
* Fryzlewicz (2007), *Unbalanced Haar technique for nonparametric function estimation*. Closest basis geometry. Check the regression model, split restrictions and thresholding before transferring results. Also compare Baranowski, Chen and Fryzlewicz (2019), *Narrowest-over-threshold detection of multiple change points and change-point-like features*, for local contrast searches.
* Kolaczyk and Nowak (2004), *Multiscale likelihood analysis and complexity penalized estimation*. Multiscale likelihood factorization and recursive partitioning for non-Gaussian data. Compare the statistical price of complexity penalties with samplewise squared loss.
* Coifman and Donoho (1995), *Translation-invariant de-noising*, and Scott (1985), *Averaged shifted histograms*. Averaging fitted outputs differs from averaging pilots before nonlinear selection. Output averages generally leave our feasible set.
* [Lerasle (2012), Cor. 4.1](https://www.numdam.org/item/10.1214/11-AIHP425.pdf), [Celisse (2014), §§3.1.1–2](https://arxiv.org/abs/0811.0802), [Arlot and Lerasle (2016), §6.1](https://jmlr.org/papers/volume17/14-296/14-296.pdf) are closer on realized loss. Check collection size and minimum cell hypotheses. [Birgé, §4](https://arxiv.org/abs/0808.1416) is close on the partition class. A comparator with a dimension charge does not evaluate the unpenalized random minimum.

A useful benchmark would compare exact pruning on one dyadic tree, exact pruning on a data-built unbalanced tree, selection among translated trees, and unrestricted optimization, first with true target and then with the same pilot. Keep final empirical masses and report paired excess loss. This separates basis choice, tree search and pilot error.
