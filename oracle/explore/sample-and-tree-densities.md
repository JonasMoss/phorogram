# Sample and tree for densities

*Written by an AI agent. No human has read this. Another AI agent checked the proofs of (a) to (c) line by line, and the examples less closely, and found no error. It carries [the theorem for white noise](sample-and-tree.md) over to densities. No literature search was done for this version, so nothing here is called new.*

## The answer

Take densities with $f\le M$, and a class that is closed under swaps of halves and under shrinking the Haar coefficients, where only shrunken densities between $\frac12$ and $\frac32$ are asked for. Then the worst risk of the best estimator from $n$ observations is the worst cost of the best tree, up to constants that depend only on $M$. Zeros of $f$ do no harm.

* **The price.** One can let each cut cost $\frac1n$, or $\frac{\bar f_I}n$ as in the survey. For such classes the two suprema agree up to constants that depend on $M$.
* **The constants must depend on $M$.** With the price $\frac{\bar f_I}n$ the risk can be smaller than the cost by a factor of order $\log M$, and larger by a factor of order $\frac M{\log M}$. With the price $\frac1n$ it can be larger by a factor of order $M$.
* So for unbounded classes the theorem is false as it stands. The right cost there is [open](#what-is-open).

## Setting

$X_1,\dots,X_n$ are independent with the density $f\in L^2[0,1]$, $n\ge1$. The loss is $\int(\hat f-f)^2$. Let $I$ be a dyadic interval and $h_I=|I|^{-1/2}(1_{\text{left half}}-1_{\text{right half}})$. Put $b_I=\int fh_I$ and $\bar f_I=\frac{P(I)}{|I|}$. Trees are as in [the note on white noise](sample-and-tree.md#setting). Let $f_T$ have the averages of $f$ on the leaves of $T$. Then $\int(f-f_T)^2=\sum_{I\notin T}b_I^2$. There are two costs:
$$A(f)=\min_T\Bigl\{\sum_{I\notin T}b_I^2+\frac{|T|}n\Bigr\},\qquad A^{\rm h}(f)=\inf_T\Bigl\{\sum_{I\notin T}b_I^2+\sum_{I\in T}\frac{\bar f_I}n\Bigr\}.$$
The first has a *flat price*, as in white noise with $\sigma^2=\frac1n$. In the second the price follows the height. By (6) of [the entry](../entries/roughness.md#6-a-histogram-from-the-sample-with-these-rates) the sum of $\int_Q(f-\bar f_Q)^2+\frac{\bar f_Q}n$ over the leaves $Q$ has the minimum $A^{\rm h}(f)+\frac1n$. The extra $\frac1n$ must go: for the class $\{1\}$ the risk is $0$.

A *swap* at $I$ exchanges the two halves of $I$ with all that $f$ does there. It is a measure-preserving rearrangement.

## The theorem

**Theorem** (**Lean** for (a), [`sample_tree_density_upper`](../lean/Survey/SampleTreeDensity.lean), (b), [`sample_tree_density_lower`](../lean/Survey/SampleTreeDensity.lean), and (c), [`sample_tree_density_height`](../lean/Survey/SampleTreeDensity.lean), with the same powers of $M$ and the constants $2400$, $1.1\cdot10^5$ and $9600$; **Paper** for (d) and for the constants below). *Let $M\ge1$, and let $\Theta\ne\emptyset$ be a set of densities with $f\le M$. Let $R$ be the minimax risk over $\Theta$.*

*(a) Without further conditions $R\le1344\,M\sup_\Theta A$.*

*(b) Suppose that*

* *(i) if $f\in\Theta$, and $f'$ is a density with $\frac12\le f'\le\frac32$ and $|b'_I|\le|b_I|$ for all $I$, then $f'\in\Theta$;*
* *(ii) if $f\in\Theta$, then every swap of $f$ is in $\Theta$.*

*Then $\sup_\Theta A\le4\cdot10^4M^2R$.*

*(c) If (i) holds, then $\frac1M\sup_\Theta A^{\rm h}\le\sup_\Theta A\le4M^2\sup_\Theta A^{\rm h}$. So under (i) and (ii)*
$$\frac{\sup_\Theta A^{\rm h}}{4\cdot10^4M^3}\le R\le5376\,M^3\sup_\Theta A^{\rm h}.$$

*(d) If $f\ge m>0$ on $\Theta$, then $R\le1344\frac Mm\sup_\Theta A^{\rm h}$, without (i) and (ii).*

*Proof of (c) and (d).* $f\le M$ gives $A^{\rm h}\le MA$. For the other bound in (c) let $f\in\Theta$ and $f'=1+\frac{f-1}{2M}$. Since $-1\le f-1\le M-1$, we have $\frac12\le f'\le\frac32$. Also $b'=\frac b{2M}$. So $f'\in\Theta$ by (i). Its heights are at least $\frac12$, so
$$A^{\rm h}(f')\ge\inf_T\Bigl\{\frac1{4M^2}\sum_{I\notin T}b_I^2+\frac{|T|}{2n}\Bigr\}\ge\frac{A(f)}{4M^2}.$$
For (d) we have $m\le1$, so $A\le\frac1mA^{\rm h}$. $\square$

**Why these conditions?**

* *All densities with $|b'_I|\le|b_I|$* would be too much to ask: the class $\{f\le M\}$ does not have this. If one drops a step down from $f$, the steps up below it can lead above $M$.
* *Shrinking the splits* $u_I=\frac{P(I^-)-P(I^+)}{P(I)}$ keeps $f\ge0$, but has the same defect. Setting $u_I=0$ raises the lower half and all peaks in it.
* *Averaging* only, that is pulling $f$ on $I$ toward $\bar f_I$, holds for nearly every class. But it shrinks all coefficients below $I$ together. The proof must shrink a large one and keep the small ones below it. We believe that averaging and swaps are not enough, but have no proof.
* Condition (i) asks for little: only for densities near the uniform one. They are all that the proof needs, because its prior leaves $f'=1$ outside the pieces that it hides.

**The classes of the survey.** Let $B_I^2=\int_I(f-\bar f_I)^2=\sum_{J\subset I}b_J^2$, $M\ge\frac32$, $p>0$, and
$$\Theta_{p,v}=\Bigl\{f\le M:\ \sum_IB_I^p|I|^{1-3p/2}\le v\text{ for all families of disjoint dyadic }I\Bigr\}.$$
This is $\{f\le M,V_p(f)\le v\}$ with dyadic intervals only. Shrinking makes every $B_I$ smaller, and $f'\le\frac32\le M$. A swap keeps the heights, and permutes the dyadic intervals of each length together with their $B_I$. So (i) and (ii) hold. The constants do not depend on $p$, $v$ or $n$, and $v$ may change with $n$.

**Condition (ii) cannot be dropped.** Let $f=(1-\ell)+1_{[0,\ell)}$ with $\ell=2^{-k}\in[\frac{\log n}n,\frac{2\log n}n)$, and let $\Theta$ be $f$ with all $f'$ from (i). Only the intervals $I_i=[0,2^{-i})$, $i<k$, have $b_I\ne0$, and $b_{I_i}^2=\ell^22^i$.

* A tree without $I_{k-1}$ loses $\frac\ell2$, and a tree with it has $k$ nodes. So $A(f)\ge c\frac{\log n}n$.
* Estimate $b_{I_i}$ by its empirical value if $\ell^22^i\ge\frac1n$, and all other coefficients by $0$. At most $\log_2(n\ell)+1$ coefficients are estimated, each with variance at most $\frac2n$. The others have together at most $\frac2n$. So $R=O(\frac{\log\log n}n)$.

**Condition (i) cannot be dropped.** Let $n=2^k$, let $f=\frac12$ on $[0,\frac13)$ and $f=\frac54$ on $[\frac13,1]$, and let $\Theta$ be all results of swaps. On each length $2^{-j}$ one interval $I$ has the jump inside, a third from one end, and $b_I^2=2^{-j}/16$.

* A tree that has the first $i$ of these intervals costs at least $\frac in+2^{-i}/16$. So $A(f)\ge c\frac{\log n}n$.
* *The estimate.* For each path $\pi$ of $k$ steps let $g_\pi$ be the density in $\Theta$ with the jump at the end of $\pi$, averaged over the intervals of length $2^{-k}$. The estimate is the $g_\pi$ with the largest $\sum_ig_\pi(X_i)$. All $\|g_\pi\|$ are equal.
* *One wrong path.* Let $\pi$ be right, and let $\pi'$ leave it in an interval $I$ of length $2^{-j}$. A swap at $I$ changes the sign of $b_I$. So $\delta=\|g_\pi-g_{\pi'}\|^2$ is between $4b_I^2=\frac14 2^{-j}$ and $2^{-j}$. The mean of $g_{\pi'}(X)-g_\pi(X)$ is $-\frac\delta2$, its variance is at most $\frac54\delta$, and it is at most $\frac34$ in size. By Bernstein's inequality $\pi'$ beats $\pi$ with probability at most $e^{-cn\delta}\le e^{-c'2^{k-j}}$.
* *Sum.* There are at most $2^{k-j}$ such $\pi'$. So $R\le\frac2n+2\sum_j2^{-j}2^{k-j}e^{-c'2^{k-j}}=O(\frac1n)$.

## Proof of (a)

If $\sup_\Theta A<\frac1n$, then the empty tree is best for every $f\in\Theta$, and $A(f)=\sum b_I^2$. This is the loss of the estimate $1$. Now let $\sup_\Theta A\ge\frac1n$.

**The estimate.** Let $P_ng=\frac1n\sum g(X_i)$. Among all trees $T$ and all functions $g$ with values in $[0,M]$ that are constant on the leaves of $T$, let $(\widehat T,\hat g)$ minimize
$$\|g\|^2-2P_ng+216\frac{M|T|}n.$$
The minimum exists: $(\varnothing,0)$ gives $0$, and the criterion is at least $-2M+216\frac{M|T|}n$, so finitely many trees matter.

**Comparison.** Let $T$ be any tree. Then $f_T$ has values in $[0,M]$. Let $u=\hat g-f_T$, and $\nu=P_n-P$. Since $\|g\|^2-2Pg=\|g-f\|^2-\|f\|^2$,
$$\|\hat g-f\|^2+216\frac{M|\widehat T|}n\le\|f_T-f\|^2+216\frac{M|T|}n+2\nu(u).$$
The function $u$ is constant on the leaves $Q$ of the tree $W=T\cup\widehat T$, and $|u|\le M$. Let $x_Q=N_Q-nP(Q)$ and $s_Q=nM|Q|\ge nP(Q)$. With $u=Mt_Q$ on $Q$, $|t_Q|\le1$,
$$2\nu(u)-\tfrac14\|u\|^2=\frac Mn\sum_Q\bigl(2t_Qx_Q-\tfrac14t_Q^2s_Q\bigr)\le\frac Mn\sum_Q\psi_Q(|x_Q|),$$
$$\psi_Q(x)=\max_{|t|\le1}\bigl(2tx-\tfrac14t^2s_Q\bigr)=\begin{cases}4x^2/s_Q&\text{if }0\le x\le s_Q/4,\\2x-s_Q/4&\text{if }x\ge s_Q/4.\end{cases}$$

**One leaf.** By Bernstein's inequality $\mathbb P(x_Q\ge r)$ and $\mathbb P(x_Q\le-r)$ are at most $\exp\bigl(-\frac{r^2}{2(s_Q+r/3)}\bigr)$. Let $y=\psi_Q(r)$.

* If $r\le\frac{s_Q}4$, then $r^2=\frac{ys_Q}4$ and $s_Q+\frac r3\le\frac{13}{12}s_Q$. The exponent is at least $\frac y9$.
* If $r>\frac{s_Q}4$, then $s_Q+\frac r3\le\frac{13}3r$ and $y\le2r$. The exponent is at least $\frac{3r}{26}\ge\frac{y}{18}$.

So $\psi_Q(x_Q^+)$ and $\psi_Q(x_Q^-)$ both exceed $y$ with probability at most $e^{-y/18}$, and
$$\mathbb Ee^{\psi_Q(x_Q^\pm)/36}\le1+\int_0^\infty\tfrac1{36}e^{y/36-y/18}dy=2.$$

**All leaves of one tree.** The counts $N_Q$ of disjoint $Q$ are negatively associated (Joag-Dev and Proschan [1983](https://doi.org/10.1214/aos/1176346079)). So the mean of a product of increasing nonnegative functions, one of each count, is at most the product of the means. The same holds for decreasing functions. Here $\psi_Q(x_Q^+)$ increases and $\psi_Q(x_Q^-)$ decreases in $N_Q$. The two are never both positive. By the Cauchy–Schwarz inequality
$$\mathbb E\exp\Bigl(\tfrac1{72}\sum_Q\psi_Q(|x_Q|)\Bigr)\le\Bigl(\mathbb Ee^{\sum\psi_Q(x_Q^+)/36}\;\mathbb Ee^{\sum\psi_Q(x_Q^-)/36}\Bigr)^{1/2}\le2^{|W|+1}.$$

**All trees.** Let $\xi=\sup_W\bigl(\sum_Q\psi_Q(|x_Q|)-216|W|\bigr)^+$. There are at most $4^D$ trees with $D$ nodes. So
$$\mathbb E\xi\le\sum_{D\ge0}4^D\int_0^\infty2^{D+1}e^{-(216D+y)/72}dy=144\sum_{D\ge0}(8e^{-3})^D<240.$$

**End.** We have $2\nu(u)\le\frac14\|u\|^2+\frac Mn(216|T|+216|\widehat T|+\xi)$ and $\|u\|^2\le2\|\hat g-f\|^2+2\|f_T-f\|^2$. So
$$\tfrac12\|\hat g-f\|^2\le\tfrac32\|f_T-f\|^2+\frac Mn(432|T|+\xi).$$
Take the best $T$. The risk is at most $864MA(f)+\frac{480M}n\le1344M\sup_\Theta A$. $\square$

## Proof of (b)

**The idea.** In white noise the prior can shrink each coefficient as it likes. Here it must stay a density. We always work near the uniform density, where the noise is $\frac1n$ everywhere. There is one danger: many small steps, each shrunk by its own factor, can add up and lead below $0$. The remedy is to take the energy that is to be hidden *from the lowest nodes first*. Then every piece of the prior is a multiple of a piece of $f$, apart from its top coefficient and some tiny ones. So it is bounded.

Let $f\in\Theta$. Let $\ell_0=2^{-k_0}$ with $\frac1n\le\ell_0<\frac2n$. Call $I$ *coarse* if $|I|>\ell_0$. Then $n|I|\ge2$. Let $T$ be a best tree among the trees of coarse intervals, and
$$A_0=\sum_{I\text{ coarse},\,I\notin T}b_I^2+\frac{|T|}n.\qquad\text{Then}\qquad A(f)\le A_0+\sum_{|Q|=\ell_0}B_Q^2.\tag{1}$$

### 1. What is paid at once

*A fact.* Let $g,g'$ be two densities with $g'\ge\frac12$ and $\chi^2=\int\frac{(g-g')^2}{g'}$. The laws of $n$ observations have total variation distance at most $\frac12\sqrt{(1+\chi^2)^n-1}=:d$. If a number is $\tau$ or $-\tau$ with probability $\frac12$ each, and the observations have the laws of $g$ or $g'$, then its Bayes risk is $\tau^2\int\frac{2qq'}{q+q'}\ge\tau^2\int\min(q,q')\ge\tau^2(1-d)$, where $q,q'$ are the two joint densities. With more random signs, give away the others. This can only lower the Bayes risk. Then add over the signs.

**Coarse coefficients.** Let $V=\sum_{I\text{ coarse}}\min(b_I^2,\frac1n)$. Let $\tau_I=\frac15\min(|b_I|,n^{-1/2})$ and $g=1+\sum_{I\text{ coarse}}\varepsilon_I\tau_Ih_I$ with independent fair signs. At each point
$$|g-1|\le\tfrac15\sum_{j\ge1}2^{-j/2}<\tfrac12,$$
as the coarse intervals around it have $n|I|\ge2,4,8,\dots$. So $g\in\Theta$ by (i). Changing one sign gives $\chi^2\le2\cdot4\tau_I^2\le\frac{0.32}n$, and $d\le0.31$. So
$$R\ge\frac{0.69}{25}V\ge\frac V{37}.\tag{2}$$

**Fine scales.** On each $Q$ with $|Q|=\ell_0$ let $g=1+\varepsilon_Q\frac{f-\bar f_Q}{2M}$, with independent fair signs. Again $\frac12\le g\le\frac32$, and $g\in\Theta$ by (i). As $0\le f\le M$, we have $B_Q^2\le\frac{M^2\ell_0}4\le\frac{M^2}{2n}$. Changing one sign gives $\chi^2\le2\cdot\frac{4B_Q^2}{4M^2}\le\frac1n$, so $d\le\frac12\sqrt{e-1}<0.66$. So
$$R\ge\frac{0.34}{4M^2}\sum_QB_Q^2\ge\frac1{12M^2}\sum_{|Q|=\ell_0}B_Q^2.\tag{3}$$

### 2. Chains

From here on all intervals are coarse. Call $I$ *visible* if $nb_I^2\ge\frac12$. There are at most $2nV$ visible $I$. Let $F$ be a finite set of intervals that has with $I\subset J$ all intervals between them, and let all its leaves (the nodes without a child in $F$) be visible. A *chain* is a maximal run $I_1\supset\dots\supset I_m$ of invisible nodes, in which each has exactly one child in $F$ and $I_{k+1}$ is the child of $I_k$. The child $J$ of $I_m$ in $F$ is not in a chain. So it is visible or has two children in $F$, and different chains have different $J$. There are fewer nodes with two children than leaves. Let $s$ be the number of visible nodes in $F$. Then there are at most $2s$ chains, and at most $2s$ nodes outside the chains.

### 3. Energy for the chains

The *energy* of $I$ is $nb_I^2$. A node outside the chains may send parts of its energy to chains whose nodes contain it, in total at most $nb_I^2$.

**Inside.** Let $F=T$. For $I\in T$ let $T_I$ be the part of $T$ from $I$ down. Without $T_I$ a tree remains. As $T$ is best, $\sum_{T_I}nb_J^2\ge|T_I|$. So the leaves of $T$ are visible. *The chains, of lengths $m_i$, can receive $a_i=\frac{m_i}2$ each.* By Hall's theorem for real amounts (max-flow and min-cut) we must check, for each set of chains, that the nodes that can send to one of them have enough. Take the chains of the set that are below no other one of it, with first nodes $I_1$. The $T_{I_1}$ are disjoint and contain all chains of the set. Let $T_{I_1}$ have $N$ nodes in chains. These have energy below $\frac12$ each. So the other nodes of $T_{I_1}$ have at least $|T_{I_1}|-\frac N2\ge\frac N2$. All of them can send to the chain of $I_1$.

**Outside.** Let $S$ be the nodes outside $T$ with $nb_I^2>1$, and $F$ all nodes outside $T$ that contain a node of $S$. The leaves of $F$ are in $S$, so they are visible. *Each $I\in S$ can send all its energy to nodes of $F$ that contain it, itself included, so that no node gets more than $1$.* For $S'\subset S$ let $U$ be the nodes of $F$ that contain a node of $S'$. The tree $T\cup U$ is not better than $T$, so $\sum_{S'}nb_I^2\le\sum_Unb_I^2\le|U|$. This is Hall's condition. Now let $a_i\le m_i$ be what the $i$th chain receives. The nodes outside the chains receive at most $2s$, so
$$\sum_Snb_I^2\le2s+\sum_ia_i.\tag{4}$$
Nodes of $S$ are not in chains. So chain $i$ receives $a_i$ from nodes outside the chains and below it.

**The lowest nodes first.** In both cases fix the $a_i$. The ways to send them form a compact set that is not empty. Take one for which the sum of (amount sent by $I$) $\times$ (depth of $I$) is largest. Let $s_I\in[0,1]$ be the part of its energy that $I$ sends, for $I\in F$ outside the chains. Then
$$s_I>0\ \Longrightarrow\ s_J=1\text{ for all }J\subsetneq I\text{ in }F\text{ outside the chains, with }b_J\ne0.\tag{5}$$
Otherwise $J$ has energy left. A chain whose nodes contain $I$ also has nodes that contain $J$. So a small amount that $I$ sends could come from $J$ instead, and the sum would grow.

### 4. The prior

Let $c_0=\frac1{42M^2}$. Let $b'_I=\sqrt{c_0s_I}\,b_I$ for the nodes of $F$ outside the chains, $b'_I=0$ for all others, and $g=1+\sum b'_Ih_I$.

**Claim.** $\frac12\le g\le\frac32$. So $g\in\Theta$ by (i).

*Proof.* Let $I$ be a largest interval with $s_I>0$. Two such intervals are disjoint, and $g=1$ outside them. Let $x\in I$. The nodes of $F$ strictly inside $I$ that contain $x$ are a run without gaps, from a half $I'$ of $I$ on. If it is empty, only the term of $I$ is left. Otherwise let $Q$ be the half, with $x\in Q$, of the last one. Then
$$\sum_{J\text{ in the run}}b_Jh_J(x)=\bar f_Q-\bar f_{I'}\in[-M,M].$$
By (5) the terms of $g-1$ for the run are $\sqrt{c_0}$ times this, without the chain nodes. The chain nodes have $|b_Jh_J(x)|\le(2n|J|)^{-1/2}$. As $n|J|\ge2,4,8,\dots$, they have together at most $\frac1{\sqrt2}\sum_{j\ge1}2^{-j/2}<1.71$. And $|b_Ih_I|$ is half the difference of two averages, so at most $\frac M2$. Hence $|g-1|\le\sqrt{c_0}(\frac32M+1.71)\le3.21M\sqrt{c_0}<\frac12$. $\square$

**Random swaps.** At each node of each chain swap the halves of $g$ with probability $\frac12$, independently, the lowest nodes first. By (ii) the result is in $\Theta$. A swap moves values, so it is still between $\frac12$ and $\frac32$. Write it as $1+\theta$. Always
$$\|\theta\|^2=E:=\frac{c_0}n\sum_ia_i.$$
At a chain node $b'=0$, and $g=1$ on its half that is not in $F$. (That half has no node of $F$, since $F$ has no gaps.) So the swaps at $I_1,\dots,I_m$ put the interval $J$ below the chain, with everything in it, on each of the $2^m$ intervals of its length in $I_1$ with probability $2^{-m}$. In the others $\theta=0$.

**Two copies.** Let $\theta,\theta'$ be independent copies. For $I\in F$ let $x_I$ be the logarithm of $\mathbb Ee^{2n\langle\theta,\theta'\rangle}$ for the part of $F$ from $I$ down, when in both copies this part starts at the same place.

* *$I$ outside the chains.* The children are at the same places in both copies, and their parts are independent. So $x_I=2nb'^2_I+\sum x_{I'}$ over the children $I'$ in $F$. Here $nb_I'^2=c_0\cdot$(energy sent by $I$).
* *$I$ first in a chain of length $m$ over $J$.* With probability $2^{-m}$ the two copies put $J$ at the same place. Otherwise the product is $0$. So $x_I=\log(1-2^{-m}+2^{-m}e^{x_J})$.

**Claim.** *For these $I$ we have $x_I\le2c_0e_I+r_I$. Here $e_I$ is the energy sent from $I$ or below to chains strictly above $I$, and $r_I=\sum2^{-m_i/2}$ over the chains that start at $I$ or below.*

*Proof* by induction from the leaves. Outside the chains both sides add up, since no energy stops at $I$. Let $I$ be first in a chain over $J$ that receives $a\le m$. Then $e_J=a+e_I$. Let $u=2c_0e_I+r_J\ge0$. By induction $x_J\le2c_0a+u$. As $c_0\le\frac{\log2}4$,
$$x_I\le\log\bigl(1-2^{-m}+2^{-m}e^{2c_0a}e^u\bigr)\le u+\log\bigl(1+2^{-m}e^{2c_0a}\bigr)\le u+2^{-m/2}.\qquad\square$$

Nothing is sent above a root of $F$, and the parts of $F$ below different roots are independent. So with $x=\log\mathbb Ee^{2n\langle\theta,\theta'\rangle}$
$$x\le\sum_i2^{-m_i/2}\le2s.\tag{6}$$

### 5. The risk

Let $X$ and $X'$ be two independent samples of size $n$ from the same $g=1+\theta$. Let $P$ be their joint law, with $\theta$ random, and $P_0$ the law if the density is $1$. Let $L=\frac{dP}{dP_0}>0$. For two densities $1+\theta$ and $1+\theta'$ we have $\int(1+\theta)(1+\theta')=1+\langle\theta,\theta'\rangle\ge0$. So
$$\mathbb E_{P_0}L^2=\mathbb E\bigl(1+\langle\theta,\theta'\rangle\bigr)^{2n}\le\mathbb Ee^{2n\langle\theta,\theta'\rangle}=e^x.$$
Let $\hat g=\hat g(X)$ be any estimate. The densities between $\frac12$ and $\frac32$ are a closed convex set in $L^2$ that contains all $g$. Projecting $\hat g$ on it makes no loss larger. So let $\hat g$ be in this set. Put $G=\prod_{i=1}^n\hat g(X'_i)$. Given $X$ this is a density of $X'$, so $\mathbb E_{P_0}G=1$. By Jensen's inequality, used twice,
$$\mathbb E_P\log G\le\mathbb E_P\log L+\log\mathbb E_P\frac GL\le\log\mathbb E_PL+0\le x.$$
On the other hand, given $\theta$ and $X$,
$$\mathbb E\log G=n\int g\log\hat g=n\Bigl(\int g\log g-\int g\log\frac g{\hat g}\Bigr)\ge n\bigl(\tfrac13\|\theta\|^2-2\|\hat g-g\|^2\bigr).$$
For the first term, $t\log t-t+1\ge\frac13(t-1)^2$ on $[\frac12,\frac32]$, since its second derivative is $\frac1t\ge\frac23$. For the second, $\int g\log\frac g{\hat g}\le\int\frac{(g-\hat g)^2}{\hat g}$. So the risk of $\hat g$ is at least $\frac E6-\frac x{2n}$, and with (6)
$$nR\ge\frac{c_0}6\sum_ia_i-s,\qquad\sum_ia_i\le\frac6{c_0}(nR+s).\tag{7}$$

### 6. The sum

Let $s_1$ and $s_2$ be the numbers of visible nodes in $T$ and in the outside $F$. Together they are at most $2nV\le74nR$, by (2).

* *Inside.* $|T|\le2s_1+\sum m_i=2s_1+2\sum a_i\le2s_1+\frac{12}{c_0}(nR+s_1)$.
* *Outside.* The coarse nodes with $nb_I^2\le1$ have at most the energy $nV\le37nR$. Those in $S$ have at most $2s_2+\frac6{c_0}(nR+s_2)$, by (4) and (7).

So
$$nA_0\le37nR+2\cdot74nR+\frac{18nR+12\cdot74nR}{c_0}=(185+38052M^2)\,nR.$$
With (1) and (3) $A(f)\le(185+38064M^2)R\le4\cdot10^4M^2R$. $\square$

## The constants must depend on $M$

*All three examples satisfy (i) and (ii).* They are all results of swaps of one $f$, together with all $f'$ that (i) then asks for. This set is closed under both, since a swap of $f'$ is a shrunken form of a swap of $f$.

### 1. $R\ge cM\sup A$

So the factor $M$ in (a) is right.

Let $M$ and $n$ be powers of $2$, $2\le M\le2^n$, and $\ell=\frac1{nM}$. Let $f=M(1\pm\varepsilon)$ on $[0,\frac1M)$, with the two signs in turn on intervals of length $\ell$, and $f=0$ elsewhere. Let $\varepsilon^2=\frac1{32}$. So $f\le2M$.

* *The tree.* All members have their coefficients on a tree with at most $\log_2M+n$ nodes. So $\sup A\le2$.
* *The risk.* There are $\frac n2$ intervals $I$ of length $2\ell$ in $[0,\frac1M)$, with $b_I^2=2\ell M^2\varepsilon^2=\frac M{16n}$. Swap them at random. Two densities that differ by one swap have $\chi^2\le\frac{(2\varepsilon M)^22\ell}{M/2}=\frac1{2n}$, so $d\le0.41$ in step 1 above. So $R\ge\frac n2\cdot0.59\cdot\frac M{16n}\ge0.018M$.

### 2. $R\ge c\frac M{\log M}\sup A^{\rm h}$

So counts are not normal: a spike with a high count is rare, but much less so than its energy says. Let $n=2^k$ be large, $m=\bigl\lfloor\frac{\log n}{8\log\log n}\bigr\rfloor$, $\beta=1-\frac mn$, and $f=\beta+m1_Q$ for an interval $Q$ of length $\frac1n$. So $M=\beta+m$.

* *The tree.* Take the $k$ intervals that contain $Q$ properly. For a swap of $f$ they cost $\frac1n\sum(\beta+\frac m{n|I|})\le\frac{k+m}n$, and for an $f'\le\frac32$ at most $\frac{3k}{2n}$. So $\sup A^{\rm h}\le C\frac{\log n}n$.
* *The risk.* Let $Q$ be uniform among the $n$ places, and let $\pi_q$ be the posterior probability of the place $q$. The Bayes estimate is the posterior mean. Its risk is $\frac{m^2}n(1-\mathbb E\sum_q\pi_q^2)=\frac{m^2}n(1-\mathbb E\pi_Q)$. Here $\pi_q$ is proportional to $(1+\frac m\beta)^{N_q}$.
* *False spikes.* Let $r=\lceil2m+2\rceil$. By Markov's inequality $N_Q\le r$ with probability at least $\frac12$. Given $N_Q=j\le r$, the other $n-j$ observations are uniform on the other $n-1$ places. Let $Y$ be the number of these with $r$ or more observations. For large $n$
$$\mathbb EY\ge(n-1)\binom{n-j}r(n-1)^{-r}\Bigl(1-\frac1{n-1}\Bigr)^n\ge cn(2r)^{-r}\ge c\sqrt n,$$
since $r\log(2r)\le(\frac{\log n}{4\log\log n}+3)\log\log n\le\frac12\log n$. By negative association $\operatorname{Var}Y\le\mathbb EY$. So $Y\ge1$ with probability tending to $1$, and then $\pi_Q\le\frac12$. Hence $\mathbb E\pi_Q\le\frac34+o(1)$ and $R\ge\frac{m^2}{5n}$ for large $n$.

So $\frac R{\sup A^{\rm h}}\ge\frac{cm^2}{\log n}\ge c'\frac{\log n}{(\log\log n)^2}\ge c''\frac M{\log M}$. The same holds for $\sup A$, which is also at most $\frac kn$.

### 3. $\sup A^{\rm h}\ge c\log M\cdot R$

So a price that follows the height can be too high. Let $k\ge4$ and $m_i=2^{k-i}$. Let $L_1\supset\dots\supset L_k$ with $|L_1|=\frac12$ and $|L_{i+1}|=2^{-m_i}|L_i|$. Let
$$f=\beta\Bigl(1+\sum_{i=1}^k2^{i-1}1_{L_i}\Bigr).$$
So $f=\beta2^i$ on $L_i\setminus L_{i+1}$, and $f=\beta2^k$ on $L_k$. The sum $\sum2^{i-1}|L_i|$ is at most $1$, so $\frac12\le\beta\le1$. Here $M=\beta2^k$ and $|L_k|=2^{1-2^k}$. Let $K$ be a large absolute constant and $n=\lceil K2^{-k}/|L_k|\rceil$. Put $\mu_i=n2^i|L_i|$. With $r=k-i$ it lies between $K2^{q_r}$ and $2K2^{q_r}$, where $q_r=2^{r+1}-2-r$. Here $c,C$ do not depend on $K$ and $k$, and $C_K$ depends on $K$.

**The cost.** Let $i_0=\lceil\frac k2\rceil$. If $T$ has all intervals that contain $L_{i_0}$ properly, then it has for each $i<i_0$ the $m_i$ intervals between $L_i$ and $L_{i+1}$, with $\bar f_I\ge\beta2^i$. So its price is at least $\sum_{i<i_0}m_i\frac{2^i}{2n}\ge ck\frac{2^k}n$. Otherwise it has a leaf $Q$ with $L_i\subsetneq Q\subset L_{i-1}$ and $i\le i_0$, where $L_0=[0,1]$. In $Q$ the density is $\beta2^{i-1}$ on a set at least as large as $L_i$, and on average at least $\beta2^i$ on $L_i$. So the bias on $Q$ is at least
$$\tfrac12|L_i|(\beta2^{i-1})^2\ge\frac{2^i\mu_i}{32n}\ge\frac{2^k}{32n}K2^{q_r-r},\qquad r\ge\lfloor\tfrac k2\rfloor\ge2.$$
As $q_r-r=2^{r+1}-2-2r$, this is at least $ck\frac{2^k}n$. So $A^{\rm h}(f)\ge ck\frac{2^k}n$.

**The risk is at most $C_K\frac{2^k}n$.** The swaps of $f$ put $L_1$ on either half of $[0,1]$, and $L_i$ on any of the $2^{m_{i-1}}$ places in $L_{i-1}$. Call these densities *high*. The others, from (i), are *low*: at most $\frac32$.

* *High or low?* Say high if some dyadic interval of length $|L_2|$ has more than $\frac74n|L_2|$ observations. A low density expects at most $\frac32n|L_2|$ in each. A high one expects at least $4\beta n|L_2|\ge2n|L_2|$ in $L_2$. There are at most $2^{2^k}$ intervals, and $n|L_2|=\frac{\mu_2}4\ge cK2^{q_{k-2}}\ge cK2^k$, since $q_{k-2}=2^{k-1}-k\ge k$. By Chernoff's bound the error has probability at most $2^{2^k}\cdot2e^{-cK2^k}$. As $n\le2K2^{2^k}$, this is at most $\frac1{n4^k}$ for large $K$. The loss is never above $4\cdot4^k$.
* *If low,* use the estimate of (a) with $M=\frac32$. All low densities have their coefficients on a path with $2^k-1$ nodes. So $A\le\frac{2^k}n$, and the risk is at most $C\frac{2^k}n$.
* *If high,* let $\widehat L_0=[0,1]$, and let $\widehat L_i$ be the interval of length $|L_i|$ in $\widehat L_{i-1}$ with the most observations. Estimate $f$ by the density with these places.
    * *Loss.* If $\widehat L_i$ is the first wrong one, the two densities agree outside $L_i\cup\widehat L_i$. So the loss is at most $4\int_{L_i}f^2\le4\sum_{j\ge i}4^j|L_j|=\frac4n\sum_{j\ge i}2^j\mu_j\le\frac Cn2^i\mu_i$. For the last step $q_r-q_{r-1}=2^r-1$, so $2^{j+1+q_{r-1}}=2^{2-2^r}2^{j+q_r}$ with $r=k-j\ge1$. These factors are at most $1$, and at most $\frac14$ for $r\ge2$.
    * *Probability.* If $\widehat L_{i-1}=L_{i-1}$, the wrong places in it have density $\beta2^{i-1}$, and $L_i$ has on average at least twice that. So $\widehat L_i$ is wrong with probability at most $2^{m_{i-1}}\cdot2e^{-c\mu_i}$, with $m_{i-1}=2^{r+1}$. For $i=1$ there is only one wrong place.
    * *Sum.* The risk is at most
    $$\frac Cn\sum_i2^i\mu_i2^{2^{r+1}}e^{-c\mu_i}\le\frac{2^k}n\sum_{r\ge0}C2^{-r}K2^{q_r}2^{2^{r+1}}e^{-cK2^{q_r}}\le C\frac{2^k}n$$
    for large $K$, since $2^{r+1}\le4\cdot2^{q_r}$ for all $r\ge0$.

So $\sup A^{\rm h}\ge ckR\ge c'\log M\cdot R$, for this $K$. Each chain costs the same in $A^{\rm h}$, as the heights double when the lengths halve. But the sample needs to hide only the first one: if that is found, the next step is plain to see.

**Numbers** (**Simulation**, and exact values; [code](sample-and-tree-densities.py)). The prior of sections 3 and 4 was built for 300 random step densities. The claims on energy, (5), the bounds for $g$ and (6) held each time. In example 2 with $n=10^6$ and $m=6$ the true place has the mean posterior probability $0.08$. The Bayes risk is $\frac{33}n$, and the path costs $\frac{32}n$. So the effect starts slowly. In example 3, for $K=8$, the least cost along the path is $2^k/n$ times $3$, $5$, $7$ and $9$ for $k=4,6,8,10$, and at most $2^k/n$ with the flat price.

## What it gives

**The rates for classes** (**Paper**). For $\Theta_{p,v}$ above, with $M\ge\frac32$ and $v$ fixed and $n\to\infty$,
$$R\asymp\sup_{\Theta_{p,v}}A\asymp n^{-2/3}\quad\bigl(\tfrac23<p\le2\bigr),\qquad R\asymp\sup_{\Theta_{p,v}}A\asymp\Bigl(\frac{\log n}n\Bigr)^{2/3}\quad\bigl(p=\tfrac23\bigr).$$
These are the rates of Theorem 8.4 in [the survey](../survey.md#the-worst-density-of-a-class). Here they follow from counting cuts alone. The class there is smaller, since it uses all intervals. So it has the upper bounds from here, but not the lower bounds.

*Upper bounds.* Let $T=\{I:B_I^2>\tau\}$. This is a tree. On the level with length $2^{-j}$ it has $N_j\le\min(2^j,v\tau^{-p/2}2^{-j(3p/2-1)})$ nodes.

* *$p>\frac23$.* Take $\tau=\frac1n$. The sum over $j$ is geometric on both sides of $2^j=v^{2/(3p)}n^{1/3}$, so $|T|\le C_pv^{2/(3p)}n^{1/3}$. There are $|T|+1$ leaves, with bias at most $\frac1n$ each. So $A(f)\le\frac{2|T|+1}n$.
* *$p=\frac23$.* Take $\tau=\frac{\log n}n$. As $\frac14M^2|I|\ge B_I^2>\tau$ in $T$, there are at most $C_M\log n$ levels, with $v\tau^{-1/3}$ nodes each. The price is at most $C_Mv(\frac{\log n}n)^{2/3}$. The leaves have $\sum B_Q^2\le\tau^{2/3}\sum B_Q^{2/3}\le\tau^{2/3}v$.

*Lower bounds.*

* *$p>\frac23$.* Let $b_I^2=\frac cn$ for all $I$ on one level with $c'n^{1/3}$ intervals, and $0$ elsewhere. An interval $I$ of length $2^{-i}$ above this level $j$ has $B_I^p|I|^{-3p/2}=(\frac{c2^j}n)^{p/2}2^{ip}$ per unit of length. This is largest at $i=j$. So $f\in\Theta_{p,v}$ for small $c,c'$, and $A(f)\ge cc'n^{-2/3}$, since each of these $I$ costs at least $\frac cn$ in or out of the tree.
* *$p=\frac23$.* Let $b_I^2=c\frac{\log n}n$ for $N$ intervals of a length of order $n^{-1/2}$, one in each dyadic interval of length $\frac1N$, with $N$ of order $c'(\frac n{\log n})^{1/3}$. An interval with $q$ of them has $B^{2/3}\le q(c\frac{\log n}n)^{1/3}$, so $f\in\Theta_{p,v}$ for small $c'$. Each of them is lost, or needs its own path of at least $\frac17\log_2n$ nodes. So $A(f)\ge c''N\frac{\log n}n$.

**Bounds on $V_p(f^2)$** (**Paper**). Let $0<a\le\frac12$ and $M\ge\frac32$. Let $\Theta_W$ have all $f$ with $a\le f\le M$ and the dyadic $V_p(f^2)\le W$. Let $f'$ be as in (i). Write $B_I(g)$ for the norm of $g-\bar g_I$ on $I$. Then
$$B_I(f'^2)\le3B_I(f')\le3B_I(f)\le\tfrac3aB_I(f^2),$$
where the last step is the [first inequality](../entries/roughness.md#proof-of-the-rates) $\bar f_IB_I(f)\le B_I(f^2)$ of the entry. So all densities that the proof of (b) uses are in $\Theta_{W'}$ with $W'=(\frac3a)^pW$. Hence $\sup_{\Theta_W}A\le4\cdot10^4M^2R(\Theta_{W'})$, and by (a) $R(\Theta_W)\le1344M\sup_{\Theta_W}A$. For $a=0$, or without $M$, the theorem says nothing about this class. Near a zero of $f$ a bound on $B_I(f^2)$ does not bound $B_I(f)$ well enough.

**Classes with poles.** The theorem covers only the part with $f\le M$. That part misses what matters: the exponent $\frac{1-2b}{1-b}$ comes from blocks of mass $\frac1n$ and height $H$, which grows with $n$. Such a block has energy and price $\frac Hn$ each in $A^{\rm h}$, and the way to it costs about $\frac{\log n}n$. So $A^{\rm h}$ sees the right order for one block, and $A$ with its flat price does not.

**The crowd floor.** The theorem does not explain it, because for bounded classes the floor is not needed. Example 2 points to the reason for it (**Conjecture**, a count and no proof). Among $\frac1h$ places of width $h$ with $nh<1$ on a base of height 1, about $\frac1h(nh)^N$ hold $N$ observations by chance. So a block can be found once its count $N$ is above $\log\frac1h/\log\frac1{nh}$.

* For $h=n^{-1-\delta}$, as at a pole, this is the constant $\frac{1+\delta}\delta$. So no logarithm should be paid. The floor $N_I\ge K(1+\log Z_I)$ allows the cut once the crowd $Z_I$ is small. The floor $K\log n$ does not.
* For $nh$ near $1$ it is about $\frac{\log n}{\log\log n}$, as in example 2. There $\frac{N^2}{n^2h}$ is lost, and this is more than the tree costs.

So the price of an address is not a number of cuts, but the count that stands out among its rivals. This is what $Z_I$ measures.

## What is open

* **Unbounded classes.** What replaces $\sup A$? The example above suggests a minimum over those trees only whose cuts stand out from the crowd. We have no lower bound of this form, and no upper bound for the crowd floor over whole classes.
* **The power of $M$.** The factor $M$ in (a) is needed. Whether the $M^2$ in (b) is needed, we do not know. For $A^{\rm h}$ the truth is between $\log M$ and $4\cdot10^4M^3$ on one side, and between $\frac M{\log M}$ and $5376M^3$ on the other.
* **A stronger (i).** In example 3 the class has, apart from swaps of $f$, only shrunken densities between $\frac12$ and $\frac32$. If all densities with smaller coefficients are in the class, the logarithm there may go away.
* **One rule.** The estimate in (a) knows $M$ and whether $\sup A<\frac1n$, but nothing else about $\Theta$. It is a histogram on a dyadic tree, with clipped heights. Whether the pruned tree with counts has the bound (a) is not clear: its floor can cost a logarithm if $\sup_\Theta A$ is near $\frac1n$.
* **Lean.** Part (d) and the examples are not in Lean. The proof in Lean differs in places. One induction with a capacity for each subtree replaces Hall's theorem and the choice of the lowest nodes. The step to the risk needs no projection on densities. The upper bound uses least squares over step functions with at most $k$ cuts and coefficients on a lattice, with no penalty, so it needs no negative association.
