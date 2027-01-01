# Flat intervals: the Rayleigh limit and the comparison with free ends

**Status.** Both theorems and all lemmas are proved in Lean, in `oracle/lean/TameBins/Flat*.lean`, with the standard axioms: `flat_limit` and `flat_compare`. This note has the statements and the ideas. No human has read this.

## 1. Results

$X_1,\dots,X_n$ are independent with density $f$, $N(x)=\#\{i:X_i<x\}$, $W=N-nF$, $\Omega=\sup W-\inf W$. $J=(\alpha,\beta)$ is a *maximal flat interval*: $f=c>0$ on $J$ up to finitely many points, and on no larger interval. $p=P(J)$, and $\nu$ is the number of observations in $J$. $R$ has the standard Rayleigh law $\Pr(R>x)=e^{-x^2/2}$. $M_J$ is the greatest number of occupied bins for the data in $J$ alone, with knots at $\alpha$ and $\beta$.

**Theorem A** (`flat_limit`). For disjoint flat intervals $J_1,\dots,J_K$
$$\Bigl(\tfrac{M_{J_k}-\mathbb E M_{J_k}}{\sqrt n}\Bigr)_{k\le K}\Rightarrow\bigl(\sqrt{p_k}\,(R_k-\sqrt{\pi/2})\bigr)_{k\le K}$$
with independent $R_k$. The means of all continuous functions of at most quadratic growth converge, and $\mathbb EM_{J_k}/\sqrt n\to\sqrt{\pi p_k/2}$.

**Theorem B** (`flat_compare`). Let $f$ be in the class `Shape`, with the knots in a closed interval $D$ that contains the support. For a best histogram $s$ let $m_J(s)$ be the number of its occupied bins in $\bar J$. There is $\Delta_n\ge0$ with $\mathbb E\Delta_n^2=o(n)$ such that almost surely for **every** best histogram $s$:

1. $m_J(s)\le M_J+\Delta_n$.
2. There is a best histogram $s'$ with the knots of $s$ and further knots in $J$ only, with $m_J(s')\ge M_J-\Delta_n$.
3. There is a best histogram $s''$ with the knots of $s$ outside of $\bar J$ and at most two knots in $\bar J$.

It matters that this holds for all best histograms at once, since they may have different knots outside of $J$.

**Consequence.** Let $g$ be the greatest number of bins of a best histogram with at most two knots in each $\bar J_k$. Then the greatest count is $\sum_kM_{J_k}+g$ up to an error with second moment $o(n)$. The flat intervals do not matter for the least count.

# Part A

## 2. The greatest count is a number of meetings

**Lemma 1** (`flat_hi`). Almost surely $M_J=\#\{1\le j\le\nu:N(\alpha+j|J|/\nu)-N(\alpha)=j\}$. *Idea.* The best partitions do not depend on the height $c$. For the height $\nu/(n|J|)$ the least loss is 0, and the knots are the places where the counting process meets its line.

## 3. The uniform sample

**Lemma 2** (`meetNo_tail`, `meet_tendsto`, `meet_bound`). For $k$ uniform observations the number $m_k$ of meetings has $\Pr(m_k>r)=\prod_{i\le r}(1-\frac ik)$. So $\mathbb Eg(m_k/\sqrt n)\to\mathbb Eg(\sqrt p\,R)$ if $k/n\to p$ and $|g'(x)|\le C(1+x)$. With $g(x)=e^{itx},x,x^2$ one lemma gives the law and the moments.

## 4. Conditioning on the numbers

**Lemma 3.** Given the indices of the observations in $J_k$, these are independent uniform on $J_k$ and independent of the rest. So $\mathbb E\prod_kg_k(M_{J_k})=\mathbb E\prod_k\bar g_k(\nu_k)$ with $\bar g_k(j)=\mathbb Eg_k(m_j)$. With $\nu_k/n\to p_k$ this gives Theorem A.

# Part B

## 5. One identity

The *chord function* $c_s$ of a histogram is linear between its knots $(x,k)$, with $c_s(x)=k$. Let $x$ be inside the bin $[l,r)$, $h_1=x-l$, $h_2=r-x$, $m=h_1h_2/(h_1+h_2)$, $D=n(\bar f_{[l,x)}-\bar f_{[x,r)})$ and $w=\frac{\Delta W_1}{h_1}-\frac{\Delta W_2}{h_2}$.

**Lemma 4.** $N(x)-c_s(x)=m(D+w)$. A new knot $(x,N(x))$ changes $n^2$ times the loss by $m(w^2-D^2)$.

So for a best histogram: a new knot does not help, hence $|D|\le|w|$ and $|N(x)-c_s(x)|\le2\Omega$. Removing a knot does not help, hence $|w|\le|D|$ at a knot. A place with $N(x)=c_s(x)$ is a *free* knot: it can be added without a change of the histogram.

## 6. The knots in $\bar J$

**Lemma 5.** They lie on one line, and all but the first and the last may be removed. This is statement 3, and it is deterministic.

**Lemmas 6 and 7** (`knot_near`, `line_near`, `bin_near`). If the errors of the counts are small near $\alpha$ and $\beta$, then for every best histogram $c_s$ is within $C\zeta\sqrt n$ of the line $\lambda$ through $(\alpha,N(\alpha))$ and $(\beta,N(\beta))$. *Idea.* $F$ bends at $\alpha$ because $J$ is maximal. So there is a knot close to $\alpha$, as otherwise the counts near $\alpha$ would be close to an affine function. Then use Lemma 4.

## 7. Bins and up-crossings

**Lemma 8.** $M_J$ is the number of up-crossings of $N$ over $\lambda$ in $J$. $m_J(s)$ is at most the number of up-crossings over the line of $s$ plus 2. With all free knots added it is at least the number of up-crossings over $c_s$ minus 6.

## 8. Up-crossings of all lines at once

**Lemmas 9 and 10** (`tube_all`). With high probability the number of up-crossings changes by at most $\epsilon\sqrt k$ for all lines within $\eta\sqrt k$ of the diagonal. The fourth moment of the largest number over all lines within $r\sqrt k$ is at most $Cr^4k^2$. *Idea.* Cut $[0,1]$ into cells, and use in each the tube lemma of [sharp-count-lean.md](sharp-count-lean.md), which holds for all curves with bounded energy at once.

## 9. Proof of Theorem B

In probability: sections 6 to 8. In mean square: on the unlikely events the error is bounded by the largest number of up-crossings over lines within $(5+4q)\sqrt n$ of the diagonal, where $\sqrt n\,q$ bounds all count errors.

In Lean no moment inequality for products is used. The error is $\Delta_n=\sqrt{nV}$, where $V$ is a small constant plus a large constant times the indicators of the unlikely events plus a small constant times a variable with bounded mean.

## 10. The rate (simulation)

If $f'$ jumps at $\alpha$, one expects $N(\alpha)-c_s(\alpha)$ of order $n^{1/3}$ and $\Delta_n/\sqrt n$ of order $n^{-1/12}$. This is not proved. For a density with slopes on $[0,.3]$ and $[.7,1]$ that is flat between them, with knots on a grid of 1500 to 2500 points, the root mean square of the error in Lemma 8 divided by $\sqrt n$ was $0.55$, $0.45$, $0.31$ for $n=3\cdot10^3,10^5,3\cdot10^6$ (200, 120 and 50 samples). From the first to the last $n$ this is a factor of $1.7$, and the order predicts $1.8$. For $(c_s(\alpha)-N(\alpha))/\sqrt n$ the factor was $3.1$, predicted $3.2$.
