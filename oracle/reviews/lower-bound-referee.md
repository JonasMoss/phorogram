# The lower bound for every density

Report on the remark "The lower bound needs no global hypothesis" in [compact-h1-referee.md](compact-h1-referee.md). It combines section 3 of
[compact-h1-counts.md](../notes/compact-h1-counts.md) ([H] here) with step 1 of section 4 of [general-densities.md](../notes/general-densities.md).

## Verdict

**Correct.** I found no gap in the idea. The remark leaves out four things (table below), all supplied here. The statement holds with these additions.

## Statement

**Setting.** $X_1,\dots,X_n$ iid with any density $f$ on $\mathbb R$. Fits $H$, loss $L$, $L_*$ and $m^-$ as in general-densities.md, with $L=\int H^2-2\int Hf$ if $f\notin L^2$. $L_*>-\infty$ for every sample (same note, section 1).

**Set $E$.** Let $E$ be the set of $x$ for which there are numbers $f(x),f'(x)$ with
$f(y)=f(x)+f'(x)(y-x)+o(|y-x|)$ as $y\to x$, for almost every $y$. This does not depend on the version of $f$, and it contains the differentiability points of every version, up to a null set. $E$ is measurable, since the condition can be tested on averages over rational intervals. Put
$$
I_E=\int_E(f|f'|)^{1/3}\,dx\in[0,\infty].
$$

**Theorem.** There is an absolute $c_*>0$ such that for every density $f$ and every finite $M>0$ there is $\tau_{f,M}>0$ with
$$
\Pr\bigl\{\text{every }H\text{ with }L(H)\le L_*+\tau_{f,M}\,n^{-3}\text{ has }m(H)\ge c_*\min(I_E,M)\,n^{2/3}\bigr\}\longrightarrow1 .
$$
So $\Pr\{m^-\ge c_*\min(I_E,M)n^{2/3}\}\to1$. If $I_E=\infty$, then $m^-/n^{2/3}\to\infty$ in probability.

Under condition (T) of [theorems.md](../notes/theorems.md) $f$ has bounded variation on each $S_k$, so $E$ contains almost every point of $\bigcup S_k$. Outside this union $f=0$ almost everywhere. Hence $I_E=I(f)$.

## Repairs to the remark

| # | Severity | Point | Repair |
|---|---|---|---|
| 1 | Minor | The argument is given for one $x$. The bin, and the point of $G$ near it, depend on the sample | All bounds are uniform in $x\in G$ and in the bin, through the single variable $\sup\lvert P_n-F\rvert$. Written out below |
| 2 | Minor | "Some version" of $f$: the set $E$, and its measurability, depend on the version | Use the definition above. Every use of (5) is under an integral, so almost every $y$ suffices |
| 3 | Minor | If $I_E=\infty$, the tolerance constant depends on $M$ | Stated in the theorem. For $I_E<\infty$ take $M=I_E$ |
| 4 | Minor | Unbounded bins, and $f\notin L^2$ in a remaining part | Unbounded bins are empty. See (c) below |

## Where [H], section 3 uses $f$

| Step | What it needs of $f$ | Range |
|---|---|---|
| Choice of $G$ | derivative on $E$, inner regularity | $G$ |
| **No long bins** | $L_*\to0$, from $H^1$ or bounded variation | **global, the only place** |
| Coordinates, energy, kept blocks | $f_0/2\le f\le3f_0$ | $h_0$-neighbourhood of $G$ |
| Block event, guards | $F$ continuous. In $t=nF/M$ the process is homogeneous whatever $f$ is | none |
| Buffer knots, comparison, key split | (5) at one point of $G$, on a bin or block shorter than $h_0/2$ | $h_0$-neighbourhood |
| Replacement of knots | changes $L$ only between two knots of $H$ | inside a block |

So everything follows once long bins near $G$ are excluded locally. Three consequences for the cases asked about:

* **$f$ unbounded near a selected point** cannot occur. (5) bounds $f$ on the whole $h_0$-neighbourhood of each $x\in G$. A point where $f$ is unbounded in every neighbourhood is not in $E$.
* **Guards do not run out of room.** Each $x\in G$ has probability at least $f_0h_0/2$ on both sides within distance $h_0$, that is $t$-length of order $n^{1/3}$, against guards of length $A\log n$. Violations further out are covered by the union bound.
* **$f=0$ or flat pieces elsewhere** only make $F$ constant there. $G$ lies where $f\ge f_0/2$, and there $F$ is bi-Lipschitz, so null sets and density points transfer.

## The combined step, self-contained

Fix finitely many classes $(f_0,g_0,\pm)$, compact sets $G$, $0<\eta\le\frac1{100}$ and $h_0>0$ such that for $x\in G$ and almost every $|y-x|\le h_0$
$$
f(x)\in[f_0,2f_0),\quad|f'(x)|\in[g_0,2g_0),\quad |f(y)-f(x)-f'(x)(y-x)|\le\eta g_0|y-x|,\quad \tfrac12f_0\le f(y)\le3f_0. \tag{5}
$$
Let $s=\sup_x|P_n(-\infty,x)-F(x)|$. By Dvoretzky–Kiefer–Wolfowitz $s^2=O_P(1/n)$ for every $F$.

> **Lemma (long bins).** Let $x\in G$. Suppose $H$ has a bin $[l,r)$, bounded or not, with $r-l\ge h_0/2$ and at distance at most $h_0/20$ from $x$. Then some fit $H'$ has
> $$L(H')-L(H)\le-\frac{g_0^2h_0^3}{1.4\cdot10^{5}}+5280\,\frac{s^2}{h_0}.$$
> If $l=-\infty$ or $r=\infty$ the same holds. Nothing is assumed about $f$ outside $[x-h_0,x+h_0]$.

*Proof.* Since $(r-x)+(x-l)\ge h_0/2$, one side is at least $h_0/4$. Let it be the right, the other case is symmetric. The distance condition gives $l\le x+h_0/20$. Put
$$
q=x+\tfrac{h_0}{10},\qquad p=\begin{cases}l,&l\ge x-h_0/20,\\ x,&\text{otherwise.}\end{cases}
$$
Then $K=[p,q]\subset[l,r)$ has $h_0/20\le|K|\le3h_0/20$ and lies within $h_0/10$ of $x$. The remaining parts are $[q,r)$, of length at least $3h_0/20$, and, if $p=x$, also $[l,x)$, of length at least $h_0/20$.
$H'$ keeps each remaining part as one bin and divides $K$ into $k=8$ equal bins.

*(a) Saving on $K$.* On $K$ write $f=\text{affine}+e$, with slope between $g_0$ and $2g_0$ in magnitude and $|e|\le\eta g_0h_0/10\le2\eta g_0|K|$. So $\|e\|_{L^2(K)}\le2\eta g_0|K|^{3/2}$.
The distance of the affine part from constants is at least $g_0|K|^{3/2}/\sqrt{12}$. Whatever the height of the old bin,
$$
\int_K(H-f)^2\ge g_0^2|K|^3\Bigl(\tfrac1{\sqrt{12}}-2\eta\Bigr)^2\ge0.072\,g_0^2|K|^3 .
$$
The averages of $f$ on the eight bins leave a bias of at most $g_0^2|K|^3\bigl(\tfrac2{8\sqrt{12}}+2\eta\bigr)^2\le0.009\,g_0^2|K|^3$. The difference is at least $0.06\,g_0^2|K|^3\ge0.06\,g_0^2h_0^3/8000$.

*(b) Noise on $K$.* Each new bin has length $|K|/8$ and $|(P_n-P)(B)|\le2s$. Total at most $8\cdot4s^2\cdot8/|K|\le5120\,s^2/h_0$.

*(c) Remaining parts.* Let $B'$ be one, bounded, with old height $h$, new height $h'=P_n(B')/|B'|$ and $\bar f=P(B')/|B'|$. Only $f\in L^1$ is needed for
$$
\int_{B'}\bigl[(h'^2-2h'f)-(h^2-2hf)\bigr]=|B'|\bigl[(h'-\bar f)^2-(h-\bar f)^2\bigr]\le\frac{(P_n-P)(B')^2}{|B'|}\le\frac{4s^2}{h_0/20}=80\frac{s^2}{h_0}.
$$
This holds however far $B'$ reaches, and however irregular $f$ is on it. If $B'$ is unbounded the bin is empty, both heights are zero and nothing changes. There are at most two parts, so at most $160\,s^2/h_0$. $\square$

**Consequence.** On the event $\{5280\,s^2/h_0\le\frac12g_0^2h_0^3/(1.4\cdot10^5)\text{ for each class}\}$, whose probability tends to one, **no** fit with
$L(H)<L_*+g_0^2h_0^3/(2.8\cdot10^5)$ has a bin of length at least $h_0/2$ within $h_0/20$ of any point of any $G$. This is simultaneous over $H$, over $x\in G$ and over bins.
It replaces the paragraph "With probability tending to one, no bin meeting a shrinking neighborhood of $G$ ..." in [H], section 3. For large $n$ a block has length below $h_0/20$, so the lemma applies to every bin that meets a kept block.

## The rest of the proof

I went through [H], section 3 again with this replacement.

1. **Selection.** Classes with $\sum\int_G(f|f'|)^{1/3}\ge\frac12\min(I_E,M)$ exist by monotone convergence. The $G$ are compact in $\mathbb R$. At $x\in E$ with $f(x)=0$ nonnegativity gives $f'(x)=0$, so nothing is lost there.
2. **Order of constants.** Crossing constants, $\delta$ from estimate (2) of [H], then $B_0,B_1,L_0,d,\rho,\gamma$, then $\eta$ (now also $\eta\le\frac1{100}$). All are absolute. Then classes, $G$, $h_0$. Then $\kappa$ and $\tau_{f,M}$. Then $n\to\infty$.
3. **Kept blocks.** The bad set $D$ is the image of the complement of $G$. It is deterministic, changes with $n$ and the block, and has relative measure at most $\delta$. Estimate (2) is uniform over such $D$, with the supremum outside the probability. This is the order needed.
4. **Bins meeting a kept block** have length below $h_0/2$, so they lie in the $h_0$-neighbourhood of every point of $G$ in them or in the block. Thus (5) holds on the whole bin, both at $x_*$ (buffers) and at the crossing observation $x\in G$ (key split).
5. **Key split.** For every cut $|\mu_b-\mu_a-\frac12f'(x)w|\le2\eta g_0w$, so $D$ has the sign of $f'(x)$ and $|D|\ge g_0ab/4$. The split identity needs only $f\in L^1$. The gain is at least $c(f_0,g_0)n^{-3}$.
   Only finitely many classes occur, so $\tau_{f,M}>0$.
6. **Conditioning.** The event of the lemma concerns the sample itself. Only the frequency of good blocks passes through the Poisson process, with failure $o(n^{-1/2})$ for each of finitely many classes.
7. **Sum.** Blocks of different classes are disjoint for large $n$ and separated by buffer knots, so no bin is counted twice.

**Infinite $I_E$.** Let $n\to\infty$ first for fixed $M$, then $M\to\infty$. This is legitimate for $m^-$. The proof gives no single tolerance $c\,n^{-3}$ that forces $m/n^{2/3}\to\infty$, because $\tau_{f,M}$ may tend to zero as $M\to\infty$.

## Scope

* **What it settles.** In [theorems.md](../notes/theorems.md) the lower bound of Theorem A holds under (T) alone, and in fact for every density with $I_E$ in place of $I(f)$. Condition (M) in Theorem 1(b) of general-densities.md is not needed for the bound on $m^-$, and the $n^{-3}$ tolerance left open there holds too.
* **What it does not settle.** Theorem B also uses strict monotonicity to force a knot at each contact. I did not examine whether that can be removed in the same way.
* **$E$ matters.** If tall thin spikes are added near every rational, $f$ can be essentially unbounded on every interval. Then $E=\varnothing$ and the theorem says nothing, even if $f$ is smooth outside a set of small measure. The proof needs (5) on whole bins, so an approximate derivative is not enough for it. I do not claim the bound fails there.

## Checks

| Check | Result |
|---|---|
| Saving in (a), 400 configurations, four error patterns $e$ (aligned, reversed, random, oscillating) at the maximal size | at least $0.082\,g_0^2\lvert K\rvert^3$, claimed $0.06$ |
| Lemma, 960 bins on 24 samples, $n=3000$ and $30{,}000$, density with a pole $(y-1)^{-0.6}$ outside the neighbourhood ($f\notin L^2$), bins reaching up to $10^8$ to the right | bound never violated. It is very loose: the noise used at most $18\,s^2/h_0$ of the allowed $5280$ |

**Verified by hand:** the lemma, and the use of (5), (2) and the guards in the list above.
**On trust:** estimate (2) of [H], refereed in [compact-h1-referee.md](compact-h1-referee.md). I checked its statement and its use, not its proof. Also the draft's tube and crossing lemmas, and DKW.
