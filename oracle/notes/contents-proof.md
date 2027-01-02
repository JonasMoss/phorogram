# The laws of the contents: the proof

**Status.** All theorems and lemmas are proved in Lean, in `Profile*.lean` and `Critical*.lean` in `oracle/lean/TameBins`, with the standard axioms. This note has the statements and the ideas. The Lean proofs take other routes in places. Referee reports by AI agents cite the longer first versions: [A](../reviews/contents-proof-referee-a.md) and [B](../reviews/contents-proof-referee-b.md) for sections 1 to 7, [one](../reviews/contents-high-referee.md) for section 8, [one](../reviews/contents-critical-referee.md) for section 9, and a [second reading](../reviews/contents-critical-reading.md) of both. No human has read this.

Another written proof for index below $\frac32$, with simulations, is [contents-tame.md](contents-tame.md). One formula for the count and the contents for every index is in [one-formula.md](one-formula.md).

## 0. Theorem and notation

$D_k(P)$ is the number of bins with $k$ observations of a best histogram $P$, and $m(P)$ the number of occupied bins. $f$ satisfies `Shape` and `LogShape` and is not a step density. All tame densities that are not step densities do. The *index* $p\in[1,\infty]$ describes the heaviest end: $-u\psi'(u)/\psi(u)\to p$ there, with $\psi=tf$, $u=|\log t|$ and $t=|x|$ or the distance to the pole.

> **Theorem** (`contents_law`; along almost every sequence of observations `tame_contents_ae`). There are laws $\pi^{(p)}$ on $\{1,2,\dots\}$, $1\le p\le\infty$, continuous in $p$, such that for every $f$ with index $p$
> $$\sup_P\sum_k\Bigl|\frac{D_k(P)}{m(P)}-\pi^{(p)}_k\Bigr|\to0\quad\text{in probability.}$$
> $\pi^{(1)}$ is the sparse law of [sparse-lean.md](sparse-lean.md), and $\pi^{(p)}_k=p_k=e^{-k}k^{k-1}/k!$ for $p\ge\frac32$.

Index 1 is `sparse_law`. If $I(f)=\int(f|f'|)^{1/3}<\infty$, in particular for $p>\frac32$, it is `count_law`. The rest is here: index in $(1,\frac32)$ in sections 1 to 7 (`low_contents_law`), and index $\frac32$ with $I(f)=\infty$ in sections 8 and 9 (`critical_law`).

**The scale.** $V(x)=n\int f$ up to $x$, $\lambda=n\,t f$, and $S(y)$ is the distance $t$ as a function of $y=V$. So $(\log S)'=1/\lambda$. In the scale $y$ the observations have rate one. For constant $\lambda$, $S=e^{y/\lambda}$: this is the *model* $\lambda$. A bin with $c$ observations and mass $y$ costs $c(c-2y)/h$.

# Part I. Index below $\frac32$

## 1. The finite problem

Given points $\xi_0<\dots<\xi_N$, there are finitely many lists of contents, and the least cost of each list is attained (Lemma 1). If $S'$ increases, the best packing has no gaps (Lemma 2).

**Proposition 3** (`no_tie_goal`). For the model $\lambda$, every $\lambda>0$, and almost all points, one list is strictly better than all others. *Idea.* Almost surely all best packings have the same force at each point, since otherwise the least cost would have a concave kink. Go from right to left. Between two knots with a force both packings are chains of stationary bins with the same start and the same energy. By Lemma A in section 9 of [one-formula.md](one-formula.md) different lists then need a special quotient of two observations.

**Lemmas 4 and 5** (`stable_of`, `local_goal`). So the best list is the same for all $S$ close to the model, and, off an event of probability $\eta$, with one tolerance for all $\lambda\in[\varepsilon,M]$.

## 2. Knots after isolated points

Let $\lambda\le M$. A block is *good* if it has a long gap, one observation $\sigma$ and a long gap, and if there are not too many observations on either side at any distance.

**Lemma 6.** In a good block the bin with $\sigma$ has no other observation and ends in the second gap, and no bin crosses the first gap. **Lemma 7.** It costs at least as much as the closed bin that ends at $\sigma$. **Proposition 8** (`block_goal`). So between two good blocks every near fit has the best list of the finite problem. **Lemma 9** (`no_cross`). No bin from outside reaches far into the region.

## 3. The law of large numbers

**Lemma 10.** Cut the region into stretches of length $L$. The part outside of the first and the last good block of a stretch is small.

**Proposition 11** (`error_law_goal`). If $\lambda$ changes slowly and stays in $[\varepsilon,M]$, the number of bins with $k$ observations in the region is $\int\rho_k(\lambda)\,dy$ up to a small share. *Idea.* In each stretch the contents are a function of the data in the stretch. So the counts of different stretches are independent up to unlikely events, and Chebyshev's inequality suffices. `many_goal`: there are at least $c$ bins per observation.

## 4. The functions $\rho_k$

**Proposition 13** (`profile_of`). $\rho_k(\lambda)$, the number of bins with $k$ observations per observation at strength $\lambda$, exists and is continuous, and $\rho_0=\sum_{k\ge1}\rho_k>0$. *Idea.* Apply section 3 to one density with two values of $L$. The two results must agree.

**Lemmas 14 and 15.** $\rho_0(\lambda)\le C\lambda^{-1/3}$. As $\lambda\to0$, averages of $\rho_k$ tend to $\frac{\sqrt e}2$ times the sparse law. The first is the bound `few_goal`, the second comes from `sparse_law`.

## 5. The laws

For $1<p<\frac32$ (`laws_goal`)
$$\pi^{(p)}_k=\frac{\Phi_k(p)}{\Phi_0(p)},\qquad\Phi_k(p)=\int_0^\infty\rho_k(s)\,s^{-1/p}ds .$$
Lemma 14 gives convergence at infinity, where $p<\frac32$ is needed. As $p\downarrow1$ small $s$ dominate, and Lemma 15 gives the sparse law.

## 6. The ends

Let $n\psi(a_n)=1$ at an end with exponent $p$. Then $n\psi(a_nv)\to v^{-p}$. The places $2va_n<u<a_n/v$ have $a_n\int_{2v}^{1/v}\rho_k(w^{-p})w^{-p}dw$ bins with $k$ observations, by section 3. All other places have at most $\epsilon(v)a_n$ bins in mean, $\epsilon(v)\to0$ (`tails_goal`).

## 7. The end of the proof

Add the ends with the least exponent. This also gives the count $m\sim\frac1p\Phi_0(p)\sum_ia_n^{(i)}$. For each $s>1$ the density $\frac{s-1}{x\log^sx}$ on $x>e$ has index $s$ (`ex_index`), so the laws are unique (`low_law_unique`).

# Part II. Index $\frac32$

## 8. Windows with many observations

$\kappa$ is the constant `countC` of the count law.

**Theorem A** (`window_cut`). Let windows $J_i=[a_i,a_i+w_i]$ have the following properties: $f(a_i+w_is)/f(a_i)\to\varphi(s)$ in $C^1[0,1]$ with $\varphi>0$, $\varphi'\ne0$, and $\nu_i=n_i\int_{J_i}f\to\infty$. Suppose

(C) with probability tending to 1, for each end $v$ of the window, each interval $[l,r)\ni v$ inside a bin of a near fit can be cut at $v$ at a cost of at most $\kappa'\nu_i^{4/3}/(n_i^2w_i)$, for every $\kappa'>0$.

Then the window has $\kappa p_kw_i^*(1+o(1))$ bins with $k$ observations in probability, for $k\ge0$ with $p_0=1$ and $w_i^*=n_i^{2/3}\int_{J_i}(f|f'|)^{1/3}$.

Without (C) no proof is known: a long bin can reach into the window from far away, and its cost depends on $f$ there.

**Proposition A1** (`unit_unif`). The law on $[0,1]$ holds for densities $\varphi_i\to\varphi$ in $C^1$. *Idea.* Carry the sample and the histogram from $\varphi_i$ to $\varphi$ by the increasing map that carries one law to the other. Contents do not change, and losses change by a factor $1+o(1)$. So the carried histogram has small excess for $\varphi$. This gives the upper bound for the count, the time that the gap $n(F_n-\int H)$ spends in a tube of width $an^{1/3}$, and the contents of the completed histogram. The lower bound for the count uses near optimality between knots, which is known for $\varphi_i$ only. So it is made there, and the tube time connects the two.

**What does not work.**

* `count_law` *for one density.* Places with bounded $\lambda$ have $o(n^{2/3})$ bins, less than its error.
* *Transport alone.* Small excess does not fix the count: bins of almost equal height can be merged at almost no cost. In simulated fits, removing 10% of the bins raised the loss by less than $10^{-4}\lambda^{4/3}$ per unit of $\log x$, while the loss has order $\lambda^{4/3}$.
* *Contacts after the transport.* A contact is a place where the gap is zero. The transport moves the gap by $o(n^{1/3})$, and a contact must be known up to a constant.

**Cuts are cheap, (C).** A cut at $v$ changes $n^2$ times the loss by $\frac{h_1h_2}h[(\bar e_1-\bar e_2)^2-(\bar p_1-\bar p_2)^2]$, where $\bar e_i$, $\bar p_i$ are the errors and the means of the counts per unit of length on both sides.

* **Lemma C** (`cut_arm`), for an arm at infinity. The errors on both sides are small except for a left part that reaches to the centre. There the negative term pays, because the density on the left is larger by a factor.
* **Lemma D** (`no_cross` in `CriticalCross`). At a pole no bin of a near fit contains the pole and a place with $n\psi\ge\Lambda$, with high probability. It is better to cut out the spike.
* **Lemma E.** So (C) holds at a pole too.

**Cells.** Lemma U (`cell_goal`). In the cells $v\le u\le v+\frac12\log2$ of an arm the density tends to $1/(1+cs)$ in $C^1$. So Theorem A holds in each cell with $n\psi(v)\ge\Lambda$ and $v\ge v_0$, with an error relative to the number of bins in the cell.

## 9. Index $\frac32$ with $I(f)=\infty$

Each cell may be bad with a small probability, and the number of cells grows with $n$. So one must bound the mean count on bad events. The first moment of the count is not enough: each cell could have $M$ times too many bins with probability $1/M$.

**Lemma H3** (the tail, `CriticalTail*.lean`). For $\varrho>0$ there is $K_\varrho$ such that in every window with $\nu\ge\nu_0$ expected observations, on which $f$ is monotone and changes by a factor of at most 2, near fits have at most $K_\varrho\nu^{2/3}+U$ bins with $\mathbb EU\le\varrho\nu^{2/3}$. *Step 1.* The number of bins is at most a variable plus a constant times the loss. Use intervals that are longer by a large factor, so that the mean of the variable is small. *Step 2.* Compare with a histogram with $\varrho_1\nu^{1/3}$ bins. Its loss has a large fixed part and a small random part. So both choices raise only the fixed part, and first moments suffice.

**Lemmas H4 and H5** (`row_goal`). So in a cell, and in a row of any number of cells, the number of bins with $k$ observations is $\kappa p_kn^{2/3}\int(f|f'|)^{1/3}$ up to an error with a small relative mean. No independence of the cells is used.

**Lemma H6 and the theorem** (`critical_law`). The places with $n\psi<\Lambda$ have $O(\Lambda u_\Lambda)$ observations, where $n\psi(u_\Lambda)=\Lambda$, and $u_\Lambda=o\bigl(n^{2/3}\int^{u_\Lambda}\psi^{2/3}\bigr)$. The centre has $O(n^{2/3})$ bins. Both are of smaller order than the rows of cells. So $m\sim\kappa n^{2/3}\int_{\{n\,df\ge1\}}(f|f'|)^{1/3}$, and the contents follow the Borel law.

**Lemma H7** (`profile_high`). $\lambda^{1/3}\rho_k(\lambda)\to\kappa p_k$ as $\lambda\to\infty$. *Idea.* Apply H5 and the definition of $\rho_k$ to the same places of the density with index $\frac54$.

**Lemma H8** (`laws_high`). So $\pi^{(p)}_k\to p_k$ as $p\uparrow\frac32$, since large $s$ dominate in $\Phi_k(p)$. With H6 and the known cases this is the theorem of section 0.

## 10. Simulations

The optimizer is heuristic: a shortest path over places next to observations and some free knots, which are then refined.

*One cell.* Poisson observations with intensity $\lambda/x$ on $[1,e^3]$, and the number $m$ of bins that end in $1<\log x\le2$.

| $\lambda$ | Samples | $\mathbb Em/\lambda^{2/3}$ | $\mathbb Em^2/(\mathbb Em)^2$ | $k=1$ | $k=2$ | $k=3$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 6000 | 0.77 | 1.35 | 0.592 | 0.221 | 0.103 |
| 10 | 3000 | 0.78 | 1.25 | 0.447 | 0.197 | 0.117 |
| 30 | 2000 | 0.79 | 1.18 | 0.398 | 0.159 | 0.099 |
| 100 | 600 | 0.75 | 1.13 | 0.353 | 0.145 | 0.084 |
| 300 | 150 | 0.70 | 1.09 | 0.332 | 0.129 | 0.085 |
| Borel | | | | 0.368 | 0.135 | 0.075 |

*Index $\frac32$ needs very large $n$.* For $\psi=u^{-3/2}$ on $u\ge1$, integration of the values above gives a share of singletons of 0.54 for $n=10^4$, 0.50 for $10^6$, 0.45 for $10^{12}$ and 0.39 for $10^{48}$. The limit is 0.368, and the error is of order $1/\log n$.
