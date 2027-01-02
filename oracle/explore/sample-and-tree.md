# What the sample can find is what a tree can approximate

*Written by an AI agent, as referee of the [first proof](../simplify/view-approximation.md#payoff-1-what-the-sample-can-find-is-what-a-tree-can-approximate). No human has read this. Another AI agent has checked this version line by line and found no error.*

## The answer

In white noise, take a class of signals that is closed under shrinking the Haar coefficients and under swapping the halves of dyadic intervals. Then the worst risk of the best estimator is, up to absolute constants, the worst cost of the best tree. Neither condition on the class can be left out.

## Setting

We observe $y_I=b_I+\sigma Z_I$ for all dyadic $I\subset[0,1]$, with independent standard normal $Z_I$. The loss is $\sum_I(\hat b_I-b_I)^2$. A *tree* is a finite set $T$ of dyadic intervals that has with $I$ every dyadic interval that contains $I$. The empty set is a tree. The cost of the best tree is
$$A(b)=\min_T\Bigl\{\sum_{I\notin T}b_I^2+\sigma^2|T|\Bigr\}.$$
The minimum exists, since there are finitely many trees of each size.

**Theorem** (**Lean**, [`sample_tree`](../lean/Survey/SampleTree.lean), with the constants $\frac1{261}$ and $184$; the proof below has others). *Let $\Theta\ne\emptyset$ be a set of square summable $b$ such that*

* *(i) if $b\in\Theta$ and $|b'_I|\le|b_I|$ for all $I$, then $b'\in\Theta$;*
* *(ii) if $b\in\Theta$ and we swap all coefficients below the left half of some $I$ with those below the right half, the halves included, the result is in $\Theta$.*

*Let $R$ be the minimax risk over $\Theta$. Then*
$$\tfrac1{700}\sup_\Theta A\le R\le205\,\sup_\Theta A.$$

**An example.** Let $B_I^2=\sum_{J\subset I}b_J^2$, and let $\Theta$ be given by $\sum_IB_I^p|I|^{1-3p/2}\le v$ for all families of disjoint dyadic $I$. This is the ball $V_p\le v$ with dyadic intervals only. Shrinking makes every $B_I$ smaller. A swap sends a family of disjoint dyadic intervals to another one with the same lengths and the same $B_I$. So (i) and (ii) hold.

**Both conditions are needed.**

* *Without (ii).* Let $\sigma=1$ and let $b$ have one coefficient $b_J^2=m$, at depth $m$. The $b'$ with $|b'_I|\le|b_I|$ satisfy (i). Here $A(b)=m$, but $J$ is known, and the risk of $y_J$ is $1$.
* *Without (i).* Let $\sigma^2=\frac1n$ with $n=2^k$. Let $f$ jump from $0$ to $1$ at $\frac13$. In each dyadic interval around $\frac13$ the jump is a third from one end. So $b_I^2=c|I|$ there, and $b_I=0$ elsewhere. Let $\Theta$ be all results of swaps. A swap moves the path and keeps the sizes. We have $A\ge c'\frac{\log n}n$. But least squares over the $2^k$ paths down to depth $k$, with $0$ below, has risk $O(\frac1n)$. Indeed a wrong path that leaves the right one at depth $j$ loses at most $C2^{-j}$. There are at most $2^{k-j}$ such paths, and each wins with probability at most $e^{-c''2^{k-j}}$. So the risk is at most $\frac Cn+C\sum_j2^{-j}2^{k-j}e^{-c''2^{k-j}}=O(\frac1n)$.

*The proof in Lean* is shorter in the lower bound. One induction on the depth takes the place of Hall's theorem, the chains, and the two parts inside and outside the best tree. Each subtree hides what its visible coefficients do not pay for. The upper bound uses least squares over trees of bounded size, and that estimator depends on $\sup_\Theta A$. The one below does not, except when $\sup_\Theta A<\sigma^2$. That both conditions are needed is **Paper**.

## Upper bound

Let $\sigma=1$, and write $Z^2(W)=\sum_{I\in W}Z_I^2$.

*If $\sup_\Theta A<1$.* A tree that is not empty costs at least $1$. So the empty tree is best for every $b\in\Theta$, and $A(b)=\sum b_I^2$. This is the risk of the estimate $0$.

*If $\sup_\Theta A\ge1$.* Let $\widehat T$ minimize $48|T|-\sum_{I\in T}y_I^2$, and let $\hat b=y$ on $\widehat T$ and $0$ elsewhere.

* *Noise on all trees at once.* Let $\xi=\sup_W(Z^2(W)-12|W|)^+$ over all trees $W$. There are at most $4^m$ trees with $m$ nodes, and $\mathbb P(\chi^2_m>t)\le2^{m/2}e^{-t/4}$. So
$$\mathbb E\xi\le\sum_{m\ge1}4^m\int_{12m}^\infty2^{m/2}e^{-t/4}dt=4\sum_{m\ge1}(4\sqrt2\,e^{-3})^m<1.6.$$
* *$\widehat T$ exists.* We have $\sum_Ty_I^2\le2\sum b_I^2+24|T|+2\xi$. So the criterion tends to infinity with $|T|$.
* *Comparison.* Let $T$ be any tree, $b_T=b$ on $T$ and $0$ elsewhere, and $W=T\cup\widehat T$. This is a tree, and $u=\hat b-b_T$ lives on it. The choice of $\widehat T$ gives
$$\|\hat b-b\|^2+48|\widehat T|\le\|b_T-b\|^2+48|T|+2\sum_{I\in W}Z_Iu_I.$$
The last term is at most $\frac14\|u\|^2+4Z^2(W)$, and $\|u\|^2\le2\|\hat b-b\|^2+2\|b_T-b\|^2$. Also $4Z^2(W)\le48|T|+48|\widehat T|+4\xi$. So
$$\tfrac12\|\hat b-b\|^2\le\tfrac32\|b_T-b\|^2+96|T|+4\xi.$$

Hence the risk is at most $192A(b)+13\le205\sup_\Theta A$.

## Lower bound

Let $\sigma=1$ and $b\in\Theta$, and let $T$ be a best tree. We show $A(b)\le700R$.

### 1. What is paid at once

Let $V=\sum_I\min(b_I^2,1)$, over all $I$. By (i), $\Theta$ contains all $b'$ with $b'_I=\pm\tau_I$ and $\tau_I=\min(|b_I|,1)$. Take independent fair signs. The Bayes risk in one coordinate is $\tau^2\,\mathbb E(1-\tanh(\tau^2+\tau Z))\ge\tau^2\,\mathbb P(Z\le-1)\ge\frac17\tau^2$. So
$$R\ge\tfrac17V.$$
Call $I$ *visible* if $b_I^2\ge\frac12$. There are at most $2V$ visible nodes. (This step is known, with $2.22$ for $7$: Donoho, Liu and MacGibbon [1990](https://doi.org/10.1214/aos/1176347758), Theorem 2 and Proposition 3.)

### 2. Chains

Let $F$ be a finite set of dyadic intervals such that with $I\subset J$ in $F$ all intervals between them are in $F$. So $F$ is a union of separate trees, each with a root. Let all its leaves be visible. A node with two children in $F$ is a *branching*. There are fewer branchings than leaves.

A *chain* is a maximal run $I_1\supset\dots\supset I_m$ of invisible nodes, in which each has exactly one child in $F$ and $I_{k+1}$ is the child of $I_k$. The child $J$ of $I_m$ in $F$ is not in a chain. So it is visible or a branching, and different chains have different $J$. Let $s$ be the number of visible nodes in $F$. Then

* there are at most $2s$ chains;
* there are at most $2s$ nodes outside the chains.

### 3. Energy for the chains

*Sending energy* from $I$ to a chain means giving it a part of $b_I^2$. We only send from nodes outside the chains, and up: to chains whose nodes contain $I$.

**Inside.** Let $F=T$. If we remove from $T$ all nodes below some $I\in T$, and $I$ itself, a tree remains. So, as $T$ is best, the part $T_I$ of $T$ from $I$ down has $\sum_{T_I}b_J^2\ge|T_I|$. In particular every leaf has $b_I^2\ge1$ and is visible.

*Claim: the chains, of lengths $m_i$, can receive $a_i=\frac{m_i}2$ each.* By Hall's theorem (for real amounts this is max-flow and min-cut) we must check, for each set of chains, that the nodes that can send to it have enough. Take the chains in the set that are below no other one of the set, with first nodes $I_1$. Their parts $T_{I_1}$ are disjoint and contain all chains of the set. All nodes of $T_{I_1}$ outside the chains can send to the chain of $I_1$. Chain nodes have $b_J^2<\frac12$. So if $T_{I_1}$ has $N$ nodes in chains, the others have at least $|T_{I_1}|-\frac N2\ge\frac N2$. This is enough.

**Outside.** Let $S$ be the nodes outside $T$ with $b_I^2>1$. This set is finite. Let $F$ be all nodes outside $T$ that contain a node of $S$. The leaves of $F$ are in $S$, so they are visible.

*Claim: each $I\in S$ can send all of $b_I^2$ to nodes of $F$ that contain it, itself included, so that no node gets more than $1$.* For $S'\subset S$ let $U$ be the nodes of $F$ that contain a node of $S'$. Then $T\cup U$ is a tree. It is not better than $T$, so $\sum_Ub_I^2\le|U|$, and hence $\sum_{S'}b_I^2\le|U|$. This is Hall's condition.

So a chain of length $m_i$ receives some $a_i\le m_i$. All of this comes from below the chain, since chain nodes are not in $S$. The nodes outside the chains receive at most $2s$.

### 4. Hiding

This step is the same for both $F$. We have chains of lengths $m_i$ that receive $a_i\le m_i$. Let $c_0=\frac{\log2}4$.

**The prior.** Let $b'_I\ge0$ with $b'^2_I=c_0\cdot$(what $I$ sends to chains), and $b'_I=0$ for all other $I$, also for the nodes in chains. Since $c_0<1$, (i) gives $b'\in\Theta$. At each node of each chain swap the halves with probability $\frac12$, independently, the lowest nodes first. By (ii) the result $\theta$ is in $\Theta$. Always $\|\theta\|^2=E:=c_0\sum_ia_i$.

*What a swap does.* The swaps at $I_1,\dots,I_m$ choose the way down from $I_1$. So the interval $J$ below the chain, with everything in it, lands on each of the $2^m$ intervals at depth $m$ below $I_1$ with probability $2^{-m}$. The other intervals there are empty.

**Two copies.** Let $\theta,\theta'$ be independent copies. We bound $\mathbb Ee^{2\langle\theta,\theta'\rangle}$. For $I\in F$ let $x_I$ be the logarithm of the same mean for the part of $F$ from $I$ down, when in both copies this part starts at the same place.

* *$I$ outside the chains.* The children are at the same places in both copies, and their parts are independent. So $x_I=2b'^2_I+\sum x_{I'}$ over the children $I'$ in $F$.
* *$I$ the first node of a chain of length $m$ over $J$.* With probability $2^{-m}$ both copies put $J$ at the same place. Otherwise they are disjoint, and the product is $0$. So $x_I=\log(1-2^{-m}+2^{-m}e^{x_J})$.

**Claim.** *For $I$ outside the chains or first in a chain, $x_I\le2c_0e_I+r_I$. Here $e_I$ is the energy sent from $I$ or below to chains strictly above $I$, and $r_I=\sum2^{-m_i/2}$ over the chains that start at $I$ or below.*

*Proof* by induction from the leaves.

* *$I$ outside the chains.* No energy stops at $I$. So $e_I$ is what $I$ itself sends, plus $\sum e_{I'}$. Also $r_I=\sum r_{I'}$.
* *$I$ first in a chain over $J$.* The chain receives $a\le m$, so $e_J=a+e_I$. Let $u=2c_0e_I+r_J\ge0$. By induction $x_J\le2c_0a+u$. Hence
$$x_I\le\log\bigl(1-2^{-m}+2^{-m}e^{2c_0a}e^u\bigr)\le u+\log\bigl(1+2^{-m}e^{2c_0a}\bigr)\le u+2^{-m}2^{m/2}.\qquad\square$$

Nothing is sent above a root. The separate trees of $F$ are independent, and their $x$ add. So the logarithm $x$ of the whole mean $\mathbb Ee^{2\langle\theta,\theta'\rangle}$ is at most $\sum_i2^{-m_i/2}$, which is at most the number of chains. By step 2, $x\le2s$.

**The risk.** Let $y,y'$ be two observations of the same $\theta$, each with its own noise of size 1. Let $P$ be their joint law, $P_0$ that of pure noise, and $L(y,y')$ the density of $P$ with respect to $P_0$. Then $\mathbb E_{P_0}L^2=\mathbb Ee^{2\langle\theta,\theta'\rangle}=e^x$, as above. Let $m(y)$ be any estimate from $y$ alone, zero where $\theta$ is always zero, and with finite risk. Put
$$g(y,y')=\exp\bigl(\langle m(y),y'\rangle-\tfrac12\|m(y)\|^2\bigr).$$
Given $y$, this is a density of $y'$, so $\mathbb E_{P_0}g=1$. Jensen's inequality, used twice, gives
$$\mathbb E_P\log g\le\mathbb E_P\log L+\log\mathbb E_P\frac gL\le\log\mathbb E_PL+0=x.$$
Given $\theta$ and $y$, the mean of $y'$ is $\theta$. So
$$\mathbb E_P\log g=\mathbb E\bigl(\langle m,\theta\rangle-\tfrac12\|m\|^2\bigr)=\tfrac12E-\tfrac12\mathbb E\|m-\theta\|^2.$$
Hence the risk of $m$ is at least $E-2x\ge E-4s$, and so $R\ge E-4s$.
With $E=c_0\sum a_i$ this is
$$\sum_ia_i\le\frac{R+4s}{c_0}.\tag{1}$$

### 5. The sum

Let $s_1$ and $s_2$ be the numbers of visible nodes in $T$ and in the outside $F$. Together they are at most $2V$.

* *Inside.* $|T|\le2s_1+\sum m_i=2s_1+2\sum a_i\le2s_1+\frac2{c_0}(R+4s_1)$.
* *Outside.* The nodes with $b_I^2\le1$ have at most $V$. Those in $S$ have at most $2s_2+\sum a_i\le2s_2+\frac1{c_0}(R+4s_2)$.

So, with $V\le7R$,
$$A(b)\le V+2(s_1+s_2)+\frac{3R+8(s_1+s_2)}{c_0}\le5V+\frac{3R+16V}{c_0}\le700R.\qquad\square$$

## Earlier work

The upper bound is model selection as in Birgé and Massart ([2001](https://doi.org/10.1007/s100970100031), Theorem 2). For some smoothness classes Donoho ([1997](https://doi.org/10.1214/aos/1069362377)) showed that the ideal tree has the minimax risk up to constants. With (i) alone, and coefficients that are small far out, the risk is between $\frac17\sup_\Theta V$ and $\sup_\Theta V$ times a logarithm (Donoho [1993](https://doi.org/10.1006/acha.1993.1008), Theorem 11), with $V=\sum_I\min(b_I^2,\sigma^2)$. For noise that is not random but only bounded there is no logarithm ((20) there). So the tree pays for what random noise can hide. For star-shaped classes, and by (i) ours are star-shaped, the risk is known in terms of local entropy ([Prasadan and Neykov 2026](https://arxiv.org/abs/2412.03832)), which must still be computed. That two random paths in a tree rarely meet is how Arias-Castro and others ([2008](https://arxiv.org/abs/math/0701668)) show when a hidden path can be found. We have not found the lower bound for all classes that are closed under shrinking and swaps. The [check](../reviews/novelty-sample-tree.md) lists what was searched, and [which papers](../../literature/to-fetch.md#for-the-tree-theorem) could not be opened.

## What is open

* Densities without a common bound. For $f\le M$ see [the note on densities](sample-and-tree-densities.md).
* The constants are far from sharp.
