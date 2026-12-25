# The variance of the rest, for tame densities, with forced knots

By an AI agent. **Status: written proof, complete up to the quoted statements in [section 13](#13-quoted-new-checked-open). Not refereed, not in Lean, except Lemma 7.** The target is the gap form of `RestSmall` in `oracle/lean/TameBins/NormalInterface.lean`. The note replaces, for the class `Shape`, the parts of [variance-all.md](variance-all.md), [variance-tails.md](variance-tails.md) = [T], [unbounded-densities.md](unbounded-densities.md) and [variance-general.md](variance-general.md) = [V] that [normal-limit.md](normal-limit.md) uses.

What is shorter here than before:

* One size threshold $\kappa_0$, a constant. No blocks of $\log^{20}n$ units.
* One lemma against long bins (Lemma 4), with an arbitrary density beyond one end of the arm.
* The guard over many scales is a sum over cells (Lemma 3), so each event belongs to one cell.
* Isolated observations (B-blocks) are needed only at tails and poles of order exactly 1.
* The flat intervals are done by two exact comparisons of costs (Lemma 10). An independent proof with a stronger statement is Theorem B of [flat-rayleigh.md](flat-rayleigh.md). Either can be used.

**Warning on another interface.** `Rest.ArmSmall` in `RestInterface.lean` is false as it stands, because of samples with a very unlikely outside. [Section 12](#12-the-interface-armsmall-and-the-new-lean-theorems) has the reason and a repaired form, which follows from this note.

## 1. The statement

**Model.** $w$ is a Poisson sample with $n\cdot$`law f` as intensity. $D$ is the domain, $J_1,\dots,J_K$ are the maximal flat intervals, $m^-$, $m^+$ the least and the greatest number of occupied bins of the best histograms. For disjoint windows $[u_i,w_i)$, $i\le M$, in increasing order, the **gaps** $G_0,\dots,G_M$ are the parts of $D$ to the left of $u_1$, between $w_i$ and $u_{i+1}$, and to the right of $w_M$. For an interval $G$ let $m_G^\pm(w)$ be the count for the *separate problem* on $G$: the observations in $G$, all bins in $\overline G$, the loss $\int H^2-2\int Hf$ with heights divided by the same $n$. For a window or a flat interval this is `winLo` or `winHi`. (An outer gap can be unbounded or contain poles, so `winCost`, which has $\int(f-H)^2$ on a bounded interval, cannot define it.)

**Theorem 1 (gap form).** Let $f$ be in `Shape`. For every $\varepsilon>0$ there are finitely many disjoint windows (`IsWindow`) of total probability at least `slopeMass f` $-\varepsilon$ such that for all large $n$, in the Poisson model, for both signs,
$$
\sum_{i=0}^M\operatorname{Var}\Delta_{G_i}\le\varepsilon n,\qquad \Delta_G=m_G-\sum_{J_k\subset G}m_{J_k}.
$$
$\Delta_{G_i}$ is a function of the data in $G_i$ only. So these variables are independent of each other and of all data in the windows, and the sum on the left is $\operatorname{Var}\sum_i\Delta_{G_i}$.

**Corollary 2.** With the same windows, for large $n$, both in the Poisson model and for fixed $n$,
$$
\operatorname{Var}\Bigl(m-\sum_im_{[u_i,w_i)}-\sum_km_{J_k}\Bigr)\le C_f\,\varepsilon n .
$$
($C_f$ does not depend on $\varepsilon$.) For fixed $n$ this is `RestSmallFor`.

Lean form of the gap form:

```lean
/-- Near-best histograms of the points X in G, with heights divided by n. -/
def NearOn (f : ℝ → ℝ) (G : Set ℝ) (n : ℕ) {k : ℕ} (X : Fin k → ℝ) (ε : ℝ) (s : List Knot) : Prop :=
  IsHist G X s ∧ ∀ s', IsHist G X s' → loss f n s ≤ loss f n s' + ε
def bestOn (f : ℝ → ℝ) (G : Set ℝ) (n : ℕ) {k : ℕ} (X : Fin k → ℝ) : Set (List ℕ) :=
  {c | ∀ ε : ℝ, 0 < ε → ∃ s, NearOn f G n X ε s ∧ contents s = c}
/-- The counts of the separate problem on G. -/
def gapLo (f : ℝ → ℝ) (G : Set ℝ) (n : ℕ) (w : Batch) : ℝ :=
  (sInf (List.length '' bestOn f (closure G) n (OracleCount.CLT.inside G w).2) : ℕ)
def gapHi (f : ℝ → ℝ) (G : Set ℝ) (n : ℕ) (w : Batch) : ℝ :=
  (sSup (List.length '' bestOn f (closure G) n (OracleCount.CLT.inside G w).2) : ℕ)

open Classical in
def GapSmallFor (gap : (ℝ → ℝ) → Set ℝ → ℕ → Batch → ℝ) (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ)
    (f : ℝ → ℝ) (D : Set ℝ) {K : ℕ} (J : Fin K → Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (u w : Fin M → ℝ) (G : Fin (M+1) → Set ℝ),
    (∀ i, IsWindow f (u i) (w i)) ∧ (∀ i, Ico (u i) (w i) ⊆ D) ∧
    Pairwise (fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j))) ∧
    slopeMass f - ε ≤ ∑ i, (law f).real (Ico (u i) (w i)) ∧
    (∀ i, (G i).OrdConnected) ∧ Pairwise (fun i j => Disjoint (G i) (G j)) ∧
    (⋃ i, G i) = D \ ⋃ i, Ico (u i) (w i) ∧
    ∀ᶠ n : ℕ in atTop, ∑ i, Var[fun b => gap f (G i) n b -
      ∑ k, if J k ⊆ G i then onFlat win f (J k) n b else 0; poissonSample (law f) n] ≤ ε * n

def GapSmall : Prop := ∀ f D, Shape f → IsDomain f D → ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J →
  GapSmallFor gapLo winLo f D J ∧ GapSmallFor gapHi winHi f D J
```

These definitions compile (imports `TameBins.NormalInterface`, `CountClt.Sorted`).

## 2. Costs, cuts, deviations

$N(I)$ is the number of observations in $I$, $y(I)=nP(I)$, $W=N-y$. For points $x<x'$ write $W(x,x')=W([x,x'))$. The loss times $n^2$ is the sum over the bins of
$$
e(B)=\frac{N(B)^2-2N(B)y(B)}{|B|}=\frac{W(B)^2-y(B)^2}{|B|},\qquad e(B)=0\text{ for unbounded }B. \tag{2.1}
$$
*Best histograms* are the limiting minimizers of [V, section 2]: knots are points of the graph of the counting function (at an observation with the left or the right count, or in a gap), an unbounded bin is allowed. Their extreme counts are $m^\pm$. If all best histograms contain one and the same knot, then the set of best histograms is a product, and each factor depends on the data on one side only. Call this **splitting**.

**Cuts.** Cut a bin of length $h$ into pieces $B_i$ of length $h_i$. Let $\mu_i$ be the mean of $nf$ on $B_i$ and $\bar\mu$ the mean on the bin. By (2.1) the cost changes by
$$
\Bigl[\sum\frac{W(B_i)^2}{h_i}-\frac{W(B)^2}h\Bigr]-\sum h_i(\mu_i-\bar\mu)^2 . \tag{2.2}
$$
For two pieces, with the cut at $p$, this is $\frac h{h_1h_2}(d^2-D^2)$, where $d$ is the distance of $W(p)$ from the chord of $W$ over the bin and $D$ the distance of $y(p)$ from the chord of $y$. For unbounded bins these are limits, with $W(B)^2/h\to0$. **So a best histogram has $D\le d$ at each point of each bin.** And
$$
d\le\frac{h_2}h|W(l,p)|+\frac{h_1}h|W(p,r)|. \tag{2.3}
$$

**Deviations.** Start at a point and move in one direction, up to any place; $V$ is the $y$-measure passed so far.

* (a) $\Pr(\exists V:\ |W|>\beta+\sigma V)\le2e^{-\sigma\beta}$ for $0<\sigma\le1$, $\beta>0$.
* (b) $\Pr(\sup_{V\le\mu}|W|>\beta)\le2\exp(-\min(\frac{\beta^2}{4\mu},\frac\beta2))$.
* (c) With $\Lambda=C\log n$, off an event of probability $n^{-9}$: $|W(x,x')|\le\sqrt{\Lambda y(x,x')}+\Lambda$ for all $x<x'$.

*Proof.* $\exp(sW-(e^s-1-s)V)$ is a martingale and $e^s-1-s\le s^2$ for $|s|\le1$. For (a) take $s=\pm\sigma$. For (b) take $|s|=\min(\frac\beta{2\mu},1)$. For (c) divide the line into at most $n$ intervals with $y\le1$ and take (b) for all pairs. $\square$

## 3. Arms and their ends

**Arms.** By `Shape` the line has finitely many pieces. A curved piece is an open interval $U$ on which $f>0$ is $C^2$, $f'\ne0$, and $f$ and $|f'|$ are monotone. In each curved piece we choose one compact window. What is left of $U$ are two **arms**, each between a window end and a special point $z$ (possibly $\pm\infty$). $t$ is the distance to $z$ (or $|x|$), $\theta=t|f'|/f$, $\theta\to L\in[0,\infty]$ at $z$, $\lambda=ntf$. The windows are chosen large enough for the finitely many "near $z$" statements below to hold on the arms. So the constants $C_f$, $c_f$ in these statements do not depend on the windows.

The end of the arm at which $|f'|$ is larger is its **top**, the other one its **bottom**. An arm has two ends: one special point and one window end, and either can be the top. In sections 4 to 6 the top is on the right (reflect if not).

**Units** at a point $y$ of an arm:
$$
\ell=\Bigl(\frac f{n|f'|^2}\Bigr)^{1/3},\quad N(y)=nf\ell=\Bigl(\frac{nf^2}{|f'|}\Bigr)^{2/3}=\Bigl(\frac\lambda\theta\Bigr)^{2/3},\quad |f'|\ell=\frac f{\sqrt N},\quad \frac t\ell=(\lambda\theta^2)^{1/3}. \tag{3.1}
$$
Length $\ell$, height $\sqrt N$ for $W$, cost $nf(y)$. In these units $\varphi=(nf-nf(y))\,\ell/\sqrt N$ has slope $\pm1$ at $y$.

**The kinds of special ends.** If $z=\pm\infty$ then $L\ge1$, and at a pole $L\le1$, by integrability. An end is **critical** if $z=\pm\infty$ or $z$ is a pole, and $L=1$. If $f(z)\in(0,\infty)$ then $L=0$.

**Lemma 1.** For each non-critical special end there is an end part $E$ of the arm (possibly empty), and a **core** $E_0\subset E$ next to $z$, for large $n$ with

1. $y(E_0)\le1$, and $\log f$ varies by at most $C_f\log n$ on $E\setminus E_0$,
2. $N\le C_fn^{0.42}$ on $E\setminus E_0$,
3. $N\ge c_fn^{0.1}$ on the rest of the arm.

*Proof.* Let $\delta=\frac1{100}$.

(i) *$L=0$ and $|f'|\to\infty$.* Here $c\,t^\delta\le f\le Ct^{-\delta}$ near $z$. Let $E=\{|f'|\ge\sqrt n\}\cup\{t\le n^{-10}\}$ and $E_0=\{t\le n^{-10}\}$. This is an end part, as $|f'|$ is monotone. Item 1 is clear. *Upper bound for $f$:* for $s\ge t$ we have $|f'(s)|\le\min(F,Cs^{-1-\delta})$ with $F=|f'(t)|$. If $f$ increases towards $z$, integrate: $f(t)\le C+\int_0^1\min(F,Cs^{-1-\delta})ds\le CF^\delta$. If not, $f\le C$. So $N^{3/2}=nf^2/F\le CnF^{2\delta-1}\le Cn^{0.51}$ on $E\setminus E_0$. On the rest $f\ge cn^{-0.1}$ and $F\le\sqrt n$, so $N^{3/2}\ge cn^{0.3}$.

(ii) *$0<L<\infty$, not critical.* $\frac{d(tf)}{dt}=f(1\pm\theta)$ has a fixed sign near $z$: at a zero of $f$ the sign is $+$, at a pole $\theta<1$, at infinity $\theta>1$. So $\lambda$ is monotone with $\lambda\to0$ at $z$, and within powers of $t$. $E=\{\lambda\le\sqrt n\}$, $E_0=\{t\le n^{-C}\}$ or $\{t\ge n^C\}$ with $C=C(L)$. As $\frac L2\le\theta\le2L$, $N\asymp\lambda^{2/3}$, which is at most $Cn^{1/3}$ on $E$ and at least $cn^{1/3}$ on the rest.

(iii) *$L=\infty$.* Then $f\to0$, $f$ is convex near $z$ (a concave $f$ has $\theta\le1$ at a finite zero, and is impossible at infinity), so $|f'|\le C$. Let $E=\{f\le n^{-2/5}\}$, $E_0=\{f\le n^{-3}\}$. As $\theta\ge100$ near $z$, $t\le Cf^{-1/100}$ at infinity, so $y(E_0)\le1$ and $\lambda\le Cn f^{0.99}$. With $\theta\ge1$ and (3.1), $N\le\lambda^{2/3}\le Cn^{0.41}$ on $E$. On the rest $N^{3/2}=nf^2/|f'|\ge cn^{1/5}$.

(iv) *The other cases* have $f(z)\in(0,\infty)$ and $|f'|\le C$. Put $E=\emptyset$. $N^{3/2}\ge cn$.

*All cases are covered:* if $L=0$ and $f(z)\in\{0,\infty\}$, then $z$ is finite and $|f'|\to\infty$. For a pole this is clear. For a zero $f$ is concave ($\theta\ge1$ for convex $f$), and a finite limit of $f'\ne0$ would give $\theta\to1$. $\square$

In cases (i), (iv) with $|f'|$ bounded below, and in (ii), (iii): $N\le C_fn^{2/3}$ on the whole arm, and also at critical ends. (In (i) by $f^2/|f'|\le CF^{2\delta-1}$, else by $\lambda\le Cn$ and $\theta\ge c$.) The exception is $f(z)\in(0,\infty)$, $f'(z)=0$.

**Bottom pieces.** Let $z=\alpha$ be a bottom with $f(\alpha)\in(0,\infty)$. Put $y_0=\inf\{y>\alpha:\ell(y)\le y-\alpha\}$. Since $\ell(y)\to0$ for fixed $y$, $y_0\to\alpha$. The arm is used from $y_0$ on. (At a bottom of type (ii) or (iii) it is used from the start $\zeta$ of $E$ on.) On $[\alpha,y_0]$, of length $\ell(y_0)$, we have $|f'|\le|f'(y_0)|$. For $y\ge y_0$ in the arm $\ell(y)\le C\ell(y_0)$, so
$$
\sup N\le C\,n\,\ell(y_0)+Cn^{2/3}=o(n)\quad\text{on all arms used.} \tag{3.2}
$$

## 4. Cells

Constants, chosen in this order: $\eta=10^{-5}$; $b$ (absolute); $K$; $\kappa_0\ge CK^2$; later $B,A,G,j_0$ for critical ends. All are **absolute**.

Fill the used part of the arm from bottom to top. Let $y$ be the point reached.

* *Low cell*, if $N(y)<\kappa_0$: $[y,y')$ with $y(y,y')=K\kappa_0$. Put $q=\sqrt{\kappa_0}$.
* *Tame cell*, if $N(y)\ge\kappa_0$ and $|f'|\le2|f'(y)|$ on $I=[y,y+K\ell(y)]$: the cell is $I$ and the run of steps after it. Put $q=\sqrt{N(y)}$.
* *Step*, if $N(y)\ge\kappa_0$ and $|f'|$ reaches $2|f'(y)|$ at a point $y'<y+K\ell(y)$: go on to $y'$.

An initial run of steps and an incomplete last cell are not cells. They are *remnants*.

**Lemma 2.** For $\kappa_0\ge CK^2$:

1. On a tame cell $f$ varies by at most a factor $1.2$. A step multiplies $N$ by at most $0.72$. So a tame cell has $y$-measure between $\frac12Kq^2$ and $8Kq^2$. A Low cell has $Kq^2$.
2. On a Low cell $f$ varies by a factor of at least $1+c(\kappa_0)$, with $c(\kappa_0)>0$.
3. If $f$ stays between $\frac12f_0$ and $2f_0$ on a cell, then $|f(\text{right end})-f(\text{left end})|\ge cKf_0/q$.

*Proof.* On $I$, $|\Delta f|\le2K|f'|\ell=2Kf/\sqrt N\le f/10$, by (3.1). The same holds in a step. After a step $|f'|$ is doubled, so $N$ gets at most the factor $(1.21/2)^{2/3}$. The changes $2K/\sqrt N$ along a run of steps are dominated by the last one, at most $2K/\sqrt{\kappa_0}$. The measures of the steps are at most $1.1KN$, with a geometric sum. This is 1.
For 2 and 3 on a Low cell use $|f'|=nf^2N^{-3/2}$, so $\int|f'|/f=\int nf\,N^{-3/2}$. If $N\le7\kappa_0$ on the cell, this is at least $K\kappa_0/(7\kappa_0)^{3/2}=cK/q$. If $N$ gets above $4\kappa_0$, then $f^2$ has grown at least by $4^{3/2}$, since $|f'|$ is nondecreasing. For $f$ between $\frac12f_0$ and $2f_0$, $N\le4^{4/3}\kappa_0<7\kappa_0$. On a tame cell $|\Delta f|\ge|f'(y)|K\ell=Kf/q$. $\square$

**Envelopes** (quoted: [V, Lemma 1]). If $n|J|\operatorname{TV}_J(f)^2\le P(J)/|J|$, there is a function $M_J$ of the data in $J$ that bounds the number of bins with first observation in $J$, for all best histograms of all problems on intervals $\supset J$, with $\|M_J\|_3\le C(\sqrt{y(J)}+1)$. Pieces of length $\ell/3$ of $I$, or of a step, satisfy this. So by Lemma 2 for each cell $R$ (for a Low cell count observations)
$$
\|M_R\|_3\le C_{K,\kappa_0}\,q . \tag{4.1}
$$
For $[\alpha,y_0]$ a bounded number of such pieces is enough, so its envelope has norm at most $C\sqrt{nP([\alpha,y_0])}+C=o(\sqrt n)$.

## 5. Guards

Let $R_0$ be a tame cell with start $y$, $I=[y,y_+]$, $q_0=\sqrt N=\sqrt{N(y)}$, and $R_1,R_2,\dots$ the next cells to the right, with starts $y_1,y_2,\dots$ and numbers $q_d$. $\Phi(x)=n\int_y^x|f-f(y)|$. For $l<y$ let $u=(y-l)/\ell$, $v=y(l,y)/N$. $x_2$ is the first point after $y_+$ with $f\notin[\frac12f(y),2f(y)]$.

* **Left guard:** $|W(l,y)|\le\sqrt N\,(b+u+v)$ for all $l<y$ (in the arm or not).
* **Right guard:** with $a_d=\sqrt K\,b\,(1+d)^{1/8}$,
  * $|W(y_d,x)|\le a_dq_d$ for $x\in R_d$, for each $d\ge1$ with $y_d<x_2$, and $|W(y_+,x)|\le a_0q_0$ for $x\in R_0\setminus I$,
  * $|W(x_2,x)|\le b\sqrt K\,q_0+\eta\,y(x_2,x)$ for $x>x_2$ in the arm.

**Lemma 3.** (1) Each guard fails with probability at most $\frac18$. A violation at a place $d$ or more cells away has probability at most $Ce^{-cd^{1/8}}$.
(2) If the right guard holds, then $|W(y_+,x)|\le C_1\sqrt K\,b\,q_0+3\eta\,\Phi(x)$ for all $x>y_+$ in the arm, with an absolute $C_1$, if $K\ge K(b,\eta)$.

*Proof of (1).* *Left.* By (a) with $\sigma=N^{-1/2}$ the failure probability is at most $2e^{-b}$, the probability of a violation at some $l$ with $u\ge u_0$ is at most $2e^{-u_0}$, and with $v\ge v_0$ at most $2e^{-v_0/4}$. Let $l$ be $d$ cells away. Either half of these cells have $f\ge\frac12f(y)$. As $|f'|$ is smaller there, $q^2\ge4^{-2/3}N$ for them and $v\ge cKd$. Or $f<\frac12f(y)$ on at least $\frac d2-1$ of them, and $f\le f(y)$ in between. Then $y-l\ge f(y)/(2|f'(y)|)$, that is $u\ge\frac12\sqrt N$. And each of these cells has $y$-measure at least 1 and $nf\le nf(y)$, so length at least $\ell/N$, that is $u\ge cd/N$. So $u\ge\max(\frac12\sqrt N,\frac{cd}N)\ge cd^{1/3}$.
*Right.* By (b) and Lemma 2 the bound in $R_d$ fails with probability at most $2\exp(-c\,b(1+d)^{1/8})$. The last bound fails with probability at most $2e^{-\eta b\sqrt K\sqrt{\kappa_0}}$. If a violation is $d$ cells away, $d_1$ of them before $x_2$ and $d_2$ after, its probability is at most $2\exp(-c\eta(b\sqrt Kq_0+\eta d_2))$, by (a). And $d_1\le Cq_0/K$: by Lemma 2 the changes of $f$ before $x_2$ add up to at least $\sum cKf(y)/q_{d'}$ and to at most $f(y)$, while $q_{d'}\le3q_0$ there, see (5.1).

*Proof of (2).* Before $x_2$, $f\le2f(y)$ and $|f'|\ge|f'(y)|$, so
$$
q_d\le3q_0,\qquad q_{d+1}\le3q_d . \tag{5.1}
$$
(For a Low cell $N\le7\kappa_0$.) Let $x\in R_d$, or let $R_d\ni x_2$. Then the sum of the bounds is at most $a_0q_0+4\sum_{d'<d}a_{d'}q_{d'}$. For a complete cell $R_{d'}$ before $x_2$, Lemma 2 gives on its second half
$$
|f-f(y)|\ge cKf(y)\,T_{d'},\quad T_{d'}=\sum_{i\le d'}\frac1{q_i},\qquad\text{so}\quad \Phi(R_{d'})\ge c_2K^2q_{d'}^2T_{d'} .
$$
($\Phi(R)$ is the part of the integral over $R$. The signs agree since $f$ is monotone.) Call $d'$ *good* if $4a_{d'}q_{d'}\le\eta\,\Phi(R_{d'})$. The good cells contribute at most $\eta\Phi(x)$. For a bad $d'\geq1$
$$
q_{d'}<\frac{4a_{d'}}{\eta c_2K^2T_{d'}},\qquad\text{so}\quad 4a_{d'}q_{d'}\le\frac{16a_{d'}^2}{\eta c_2K^2T_{d'}},\qquad T_{d'}-T_{d'-1}=\frac1{q_{d'}}>\rho_{d'}T_{d'},\quad\rho_{d'}=\frac{\eta c_2K^2}{4a_{d'}} .
$$
For $K\ge K(b,\eta)$, $\rho_{d'}\ge(1+d')^{-1/8}$. Let $d'$ be the $m$-th bad cell. $T_{d'}\ge T_0\,\exp(m\rho_{d'})$ with $T_0=1/q_0$, and by (5.1) $T_{d'}\ge(1+d')/(3q_0)$. With $a_{d'}^2=Kb^2(1+d')^{1/4}$ the bad cells contribute at most
$$
\frac{Cb^2}{\eta K}\,q_0\sum_{m\ge1}(1+d')^{1/4}\min\Bigl(\frac1{1+d'},\ e^{-m(1+d')^{-1/8}}\Bigr)\le\frac{C'b^2}{\eta K}\,q_0\le q_0 .
$$
The sum converges: if $1+d'\le m^4$, the term is at most $m\,e^{-\sqrt m}$, otherwise at most $(1+d')^{-3/4}\le m^{-3}$. This proves (2) up to $x_2$.
Beyond $x_2$, $f$ is monotone, so $|f-f(y)|\ge\frac12f$ and $y(x_2,x)\le2\Phi(x)$. $\square$

## 6. No long bins, and the forced knot

**Lemma 4.** Let the guards of the tame cell $R_0$ hold and $|W(y,x)|\le K\sqrt N$ on $I$. Let $S=[s,s']\subset I$ with $s'-s\ge\frac K5\ell$. Then no best histogram has a bin $[l,r)\supset S$ such that $r$ is in the arm. ($l$ is arbitrary, $l=-\infty$ allowed. **Nothing is assumed about $f$ to the left of the arm.**)

*Proof.* Units at $y$. $H=r-s\ge\frac K5$, $\psi=|\varphi-\varphi(s)|$ on $[s,r]$, $\Phi_s=\int_s^r\psi$. As $|f'|$ is nondecreasing, $\psi$ is convex with $\psi(s)=0$, $\psi'\ge1$. So $\Phi_s\ge\frac12H^2$. Let $g(x)$ be the difference of $y(l,x)$ and the chord of $y$ over $[l,r]$, in units and with the sign of $\psi$. Then $D(p)=|g(p)|$, $g(r)=0$.

*Two candidates,* $p_1=s$, $p_2=s+\frac H2$. If $g(s)>\frac14\Phi_s$ then $D(p_1)\ge\frac14\Phi_s$. Otherwise note that $\frac d{dx}g=\psi-\text{const}$ on $[s,r]$ with $\int_s^r\psi=\Phi_s$, so $g(p_2)=\frac12g(s)-(\frac12\Phi_s-\int_s^{p_2}\psi)$. By convexity $\int_s^{p_2}\psi=\frac12\int_0^H\psi(s+\frac x2)dx\le\frac14\Phi_s$. So $g(p_2)\le\frac18\Phi_s-\frac14\Phi_s$. **One of the two has $D(p)\ge\frac18\Phi_s$.** Take this $p$.

*Noise.* (If $l\ge y$ put $u=v=0$ and omit the left guard.) Let $\Phi_y=\int_y^r|\varphi|$. As $|\varphi|\le2K$ on $I$, $\Phi_y\le2K^2+2KH+\Phi_s\le121\,\Phi_s$. By (2.3), the hypothesis and Lemma 3 (2)
$$
d(p)\le\frac{h_2}h(b+u+v)+3\bigl(K+C_1\sqrt K\,b+3\eta\Phi_y\bigr),\qquad h_2=r-p\le H .
$$
Here $\frac{h_2}hu\le H$. And $v=u+N^{-1/2}\int_l^y\varphi$. By definition of $D$, $\frac{h_2}h\int_l^p\varphi=\pm D(p)+\frac{h_1}h\int_p^r\varphi$, so $\frac{h_2}hv\le H+N^{-1/2}(D(p)+2\Phi_y)$. **This is the step that allows large masses on the left.** With $H\le10\Phi_s/K$, $K\le5H$ and $\Phi_s\geq K^2/50$
$$
d(p)\le\kappa_0^{-1/2}D(p)+\Phi_s\Bigl(\frac{C(1+b)}{\sqrt K}+242\,\kappa_0^{-1/2}+1100\,\eta\Bigr)<D(p)
$$
for $K$ and then $\kappa_0$ large. This contradicts $D\le d$. The case $l=-\infty$ is the limit $h_1\to\infty$ of the same inequalities. $\square$

**Shape.** The *shape event* of the cell depends on the data in $I$ only: there is an observation $\tau$ in the middle half of $I$ such that $W$, measured from $(\tau,W(\tau-))$ in units, has the shape of `CountClt.Force.Shape` with slope ratio $\Lambda=2$ and radius $R=\frac K4$ (a corner of slope 244 up to height 20, then $-\frac14|t|$, up to small errors). It has probability at least $p_K>0$ for all $N\ge\kappa_0(K)$ (quoted: `shape_prob_unif`, applied to $I$ moved to $[0,1]$. In Lean the sample size there is a natural number with $n'=T^3$. Here take $T=\sqrt N$, up to rounding, and `PointsLaw.move_law`.) On it $|W(y,x)|\le K\sqrt N$ on $I$, if $K$ is large.

**Lemma 5.** On the shape event and the guards, every best histogram of a problem on an interval that contains $R_0$ has the knot $(\tau,W(\tau-))$, unless a bin that meets $I$ ends beyond the top of the arm.

*Proof.* By Lemma 4 there are knots in $[\tau+2\ell,\tau+R\ell]$ and in $[\tau-R\ell,\tau-2\ell]$. Between them the chain is cheapest, $|\varphi'|\in[1,2]$, and `forced_knot` or `forced_knot_anti` applies ([V, Lemma 3] on paper). $\square$

The same guards serve all sub-problems (a gap, a window, the whole domain), since these have fewer bins.

## 7. Tops

"A bin ends beyond the top" is excluded as follows. If the top is a window end, it is a knot of the gap problem and there is nothing to do.

**Lemma 6 (no bin contains a long steep stretch).** Let $Q=[a,a+H\ell]$ lie in an arm, units at $a$ (the bottom end), $f\le2f(a)$ on $Q$, $H^3\ge C\Lambda$, $N(a)\ge C\Lambda^2$. On the event (c) no best histogram has a bin $\supset Q$. **$f$ is arbitrary outside $Q$.**

*Proof.* Cut a bin $[l,r)\supset Q$ at $x_i=a+\frac i4H$, $i=1,2,3$, into pieces $A_1,\dots,A_4$, each of length at least $\frac H4$. Costs are in units, $m_i$ is the mean of $nf$ on $A_i$ divided by $nf(a)$. By (2.2) and (c) the noise rises by at most
$$
\sum_i\Bigl(2\Lambda m_i+\frac{8\Lambda^2}{NH}\Bigr).
$$
The bias falls by $\Gamma=\sum h_i(\bar\varphi_i-\bar\varphi)^2=\sum(\Delta_ig)^2/h_i$ with $g$ as in Lemma 4. As $|g''|=|\varphi'|\ge1$ on $Q$ with a fixed sign, the second difference of $g$ at $x_1,x_2,x_3$ is at least $\frac{H^2}{16}$, so $\Gamma\ge\frac{H^3}{128}$. For two neighbours $\Gamma\ge\frac{h_ih_{i+1}}{h_i+h_{i+1}}N(m_i-m_{i+1})^2\ge\frac{NH}8(m_i-m_{i+1})^2$. Now $m_2,m_3\le2$. If $m_1\le4$, then $2\Lambda m_1\le8\Lambda$. If $m_1>4$, then $2\Lambda m_1\le\frac1{16}\cdot\frac{NH}8(m_1/2)^2$. The same for $m_4$. So the bias falls by more. $\square$

**Tops at special points, not critical.** Let $\omega=\log n$, $\zeta$ the start of $E$ ($\zeta=\beta$, the special point, if $E=\emptyset$), and
$$
\beta'=\text{the last point before }\zeta\text{ with }t\ge\omega\,\ell .
$$
$\beta'\to\beta$. Put $Q=[\beta',\beta'+\frac12t(\beta')]$. Then $H\ge\frac\omega2$. $N(\beta')\ge c_fn^{0.1}$. (In case (ii) $t/\ell\ge cn^{1/6}$ by (3.1) and $\beta'=\zeta$.) $f\le2f(\beta')$ on $Q$: if $f$ increases towards $\beta$, then $f(t/2)/f(t)\to2^L$ with $L<1$, or $f(\beta)<\infty$. So Lemma 6 applies: **off an event of probability $n^{-9}$ no bin that meets the arm before $\beta'$ goes beyond the middle of $[\beta',\beta]$.** The tame cells before $\beta'$ are the counted ones. Their right guards refer to the arm up to the end of $Q$, and the cells are continued there.

**Lemma 7 (critical poles).** Let the arm end at a critical pole $z=0$, $t>0$ in the arm, and $y(0,q)=\Lambda^2$. On (c), for large $n$, every best histogram on an interval that contains the arm has a knot in $[0,2q]$, **whatever $f$ is outside of $[0,3q]$.** So it has no bin $[l,r)$ with $l<0$, $r>2q$, also if $r$ is beyond the arm.

*Proof.* Let $K=2\Lambda$ and $\mu=\frac{y(0,q)}q$. By (c), $W^2\le2\Lambda y+2\Lambda^2\le K(y+K)$ for each interval with $y$-measure $y$. As $q\to0$ for $n\to\infty$, for large $n$ we have $\Lambda\ge400$, that is $\mu q=\Lambda^2\ge200K$, and $[0,3q]$ is in the arm, with $\theta\ge\frac78$ there. So $\frac{d\log\lambda}{d\log t}=1-\theta\le\frac18$ on $(0,q]$, and $y(0,q)\ge\int_0^q\lambda(q)\bigl(\frac tq\bigr)^{1/8}\frac{dt}t=8\lambda(q)$. As $f$ falls in $t$, the mean of $nf$ on $[q,x)$, $q<x\le3q$, is at most $\frac{\lambda(q)}q\le\frac\mu8$.

*One piece.* Let a piece have length $d\ge q$, the count $N$ and the mean $m$ of $nf$. Then for every $h\ge0$
$$
\frac{N^2-2Nmd}d\le\bigl(dh^2-2hmd\bigr)-\frac q2(m-h)^2+Kh+\frac{2K^2}q . \tag{7.1}
$$
For the left side is $\frac{W^2}d-m^2d\le Km+\frac{K^2}d-m^2d$, the bracket is $d(m-h)^2-m^2d$, and $K(m-h)\le\frac q2(m-h)^2+\frac{K^2}{2q}$.

*The cuts.* Suppose there is no knot in $[0,2q]$. $N(0,q)\ge\Lambda^2-\Lambda^{3/2}-\Lambda>0$, so there is a bin $B=[l,r)\supset[0,2q]$. Let $h=\frac{N(B)}{|B|}$, and $h=0$ if $B$ is unbounded. Cut $B$ at $q$, also at $0$ if $l\le-q$, and also at $2q$ if $r\ge3q$. There are at most four pieces, all of length at least $q$. For the bounded pieces take the sum of (7.1). The brackets add up to $|B|h^2-2h\,y(B)$, which is the cost of $B$. (If $B$ is unbounded, this cost, the brackets and the costs of the unbounded pieces are 0.) Let $m_1$ and $m_2$ be the means on the pieces to the left and to the right of $q$. The left piece is $[0,q)$ or has length less than $2q$, so $m_1\ge\frac\mu2$. The right piece is in $[q,3q]$, so $m_2\le\frac\mu8$. Hence the cost changes by at most
$$
-\frac q2\bigl[(m_1-h)^2+(m_2-h)^2\bigr]+4Kh+\frac{8K^2}q . \tag{7.2}
$$
Let $M=\mu q\ge200K$ and $x=hq$. If $x\le\frac5{16}M$, then $m_1q-x\ge\frac3{16}M$, and $q$ times (7.2) is at most $-\frac9{512}M^2+\frac54KM+8K^2<0$. If $x\ge\frac5{16}M$, then $x-m_2q\ge x-\frac M8\ge\frac35x$, and $q$ times (7.2) is at most $-\frac9{50}x^2+4Kx+8K^2<0$, as $x\ge62K$. So the cuts gain, a contradiction. $\square$

*In Lean:* `TameBins.Edge.poleKnot` in [EdgePole.lean](../lean/TameBins/EdgePole.lean), for exactly $n$ observations. There $K=1536\log n$, the bound for $W^2$ is needed only for the intervals with an end at $0$, $q$ or $2q$, and it fails with probability at most $n^{-2}$ (a larger constant gives any other power). For one sample (`knot_of_calm`) the hypothesis is $y(0,q)\ge200K$. (7.1) is `price_piece` and the comparison is `cuts_gain` in [EdgePoleCost.lean](../lean/TameBins/EdgePoleCost.lean).

*Remark on the referee's repair.* An earlier proof needed $r$ in the arm, and [the report](../reviews/tame-cuts-referee.md) (finding 1) repaired this with the cut at $2q$. The proof above replaces both.

So the bins that meet $\{t\ge2q\}$ stay in $t\ge0$, that is in the closed arm. At a critical infinite end the top is a window end.

## 8. Critical ends: isolated observations

On the arm of a critical end $\frac12\le\theta\le2$. We use the coordinate $t>0$, whichever end is on the left. $f$ is decreasing in $t$. For $x<r$ in the arm
$$
y(x,r)\le2\lambda(x)\sqrt{r/x} . \tag{8.1}
$$
On a Low cell $\lambda\le K_0:=C\kappa_0^{3/2}$. (At its start $\lambda=\theta N^{3/2}\le2\kappa_0^{3/2}$, and if $\lambda$ gets above 4 times this number on the cell, then its $y$-measure $\int\lambda\,\frac{dt}t$ is at least $c\lambda_{\max}$, so $\lambda_{\max}\le CK\kappa_0$.) A **group** is a block $[x_1,x_2)$ of $j_0$ consecutive Low cells, in the coordinate $t$. Choose, in this order, an absolute $B$, then $A$, $G$, $j_0$ with
$$
B+4K_0\sqrt\sigma\le\tfrac{\sigma-1}2\ (\sigma\ge A),\qquad G=8K_0+2B+8,\qquad j_0K\kappa_0\ge G+1+K_0\ln A .
$$
**Group event.** Let $x_1<g<g'<x_2$ with $y(x_1,g)=G$, $y(g,g')=1$. The group contains exactly one observation $\tau$, and $\tau\in[g,g')$. And for $l<x_1$, $r>x_2$ in the arm, $l\ge0$,
$$
N(l,x_1)\le\tfrac32y(l,x_1)+B,\qquad N(x_2,r)\le2y(x_2,r)+B. \tag{8.2}
$$
By (a) each condition in (8.2) holds with probability at least $\frac78$, and is violated $d$ or more cells away with probability at most $Ce^{-cd}$. The inner event has a probability $p(K,\kappa_0)>0$.

**Lemma 8** ([T, Lemma 4], shorter as no bin crosses the pole). On the group event every best histogram whose bins that meet the group lie in the closed arm has the knot $\tau$ with the count on the side of larger $t$.

*Proof.* Since $\lambda\le K_0$, $x_2\ge A\tau$. With (8.1), (8.2) for $r>x_2$
$$
N(\tau,r)\le B+4K_0\sqrt{r/\tau}\le\frac{r-\tau}{2\tau},\qquad N(\tau,r)=0\text{ for }r\le x_2 . \tag{8.3}
$$
($N(\tau,r)$ does not count $\tau$.) If the claim is false, $\tau$ is in a bin from $l$ to $r$ with $0\le l\le\tau<r\le\infty$, which continues beyond $\tau$. Let $H_1,H_2$ be the heights $N/h$ on the two sides of a cut just beyond $\tau$, $\mu_1$, $\mu_2$ the means of $nf$. By (2.2) the cut gains if $0<H_1-H_2<2(\mu_1-\mu_2)$.

*Step 1: $l<x_1$, or $y(l,\tau)\ge K_0+1$.* $H_1\ge\frac1{\tau-l}\ge\frac1\tau>\frac1{2\tau}\ge H_2$, and $\mu_2\le nf(\tau)\le\frac{K_0}\tau\le\frac{K_0}{\tau-l}$. So $N[l,\tau]+2K_0<2y(l,\tau)$ is enough. For $l\ge x_1$ this is $1+2K_0<2y(l,\tau)$. For $l<x_1$ the left side is at most $\frac32y(l,x_1)+B+1+2K_0$ and the right side at least $2y(l,x_1)+2G$. (For $r=\infty$, $H_2=\mu_2=0$.)

*Step 2: $l\ge x_1$, $y(l,\tau)<K_0+1$.* Let $l_0$ be the last knot $\le x_1$ and $k>x_1$ the next one, $k\le l$. The bins between $k$ and $l$ are empty. Let $y(q',\tau)=\frac G2$. Then $x_1<q'<l$. New chain: $l_0,\min(k,q'),q',\tau,r$, and all else as before.

* *The bin from $l_0$.* If $k>q'$, it is cut at $q'$ and the part cut off is empty. With $c_1=N(l_0,x_1)$ this does not raise the cost if $c_1=0$, or if $c_1+2\mu_2(q'-l_0)<2y(l_0,q')$. Here $\mu_2\le K_0/q'$, and $c_1+2K_0\le\frac32y(l_0,x_1)+B+2K_0<2y(l_0,x_1)+G\le2y(l_0,q')$.
* *The bin $[q',\tau]$* costs $\frac{1-G}{\tau-q'}\le-\frac{G-1}\tau$.
* *The bin $(\tau,r)$ against $[l,r)$.* For $r=\infty$ both cost 0. Otherwise put $c_2=N(\tau,r)$, $y_2=y(\tau,r)$, $y'=y(l,\tau)$. By (2.1) the difference is at most
$$
c_2^2\frac{\tau-l}{(r-\tau)(r-l)}+\frac{2y_2}{r-l}+\frac{2y'}{r-l}+\frac{2c_2y'}{r-l}\le\frac1{4\tau}+\frac{2K_0}\tau+\frac{4(K_0+1)}\tau+\frac{K_0+1}\tau .
$$
By (8.3) $\frac{c_2}{r-\tau}\le\frac1{2\tau}$, which bounds the first and the last term. $y_2\le nf(\tau)(r-\tau)$. For the third: if $\tau-l\ge\frac\tau2$ use $y'<K_0+1$. Otherwise $y'\le nf(l)(\tau-l)\le\frac{2K_0}\tau(r-l)$.

Since $G-1>7K_0+6$, the new chain is strictly cheaper. $\square$

## 9. The variance of the counted bins

Fix a gap $G$. **Units** (places where a knot can be forced) are the tame cells before $\beta'$, and in critical arms also the groups. A unit is *decoupled* if its inner event (shape or pattern) and its two guards hold. The *counted* cells are the tame cells of all arms (before $\beta'$, outside of $E$), and all Low cells of critical arms. By Lemma 1 (3) non-critical arms have no Low cells outside of $E$ before $\beta'$. In critical arms $2j_0$ consecutive cells always contain a unit. The row of a critical infinite end starts where $y(\text{beyond})=1$. The counted row at a critical pole stops at $t=2q$.

Let $\mathcal T$ be the set of counted cells, and for a best histogram $S$ with extreme count let $m_j(S)$ be the number of its bins with first observation in cell $j$. Put
$$
Y=\max_S\sum_{j\in\mathcal T}m_j(S),\qquad\Delta_G=Y+\mathcal R. \tag{9.1}
$$
The maximum respects splitting: over a product of sets the maximum of a sum is the sum of the maxima. **So no rule for ties is needed.**

**Lemma 9.** Let $u$ consecutive counted cells of one arm be given. The probability that no unit among them is decoupled is at most $Ce^{-cu^{1/16}}$. The same holds for "decoupled for the data and also for the data after one independent piece outside these $u$ cells has been resampled".

*Proof.* Truncate the guards at a distance of $\sqrt u$ cells. By Lemma 3 (1) and section 8 this changes something with probability at most $Cue^{-cu^{1/16}}$, for both samples. Take $c\sqrt u$ units, $3\sqrt u$ cells apart and $\sqrt u$ away from the ends of the run. Their truncated events use disjoint data inside the run, so they are independent and the same for both samples. The guards use other data than the inner event. So each has probability at least $\frac34\min(p_K,p(K,\kappa_0))$. $\square$

**Proposition 1.** $\operatorname{Var}Y\le C\,nP\bigl(G\cap\{f'\ne0\}\bigr)+o(n)$, where $C$ is an absolute constant.

*Proof.* Efron–Stein. The independent pieces are the cells, and the rest of $G$ in at most $C_f$ pieces: flat intervals, zero intervals, bottom pieces, remnants, the parts $E$ at bottoms, the parts from $\beta'$ to the special point at tops, the cores at critical ends. Let $O$ be the event that (c) fails for one of the two samples. Off $O$, by sections 6 to 8, a decoupled unit gives a knot common to all best histograms, and the same knot for both samples if both are decoupled there.
Resample piece $i$. Let $A_i$ be the set of counted cells $j$ with no doubly decoupled unit strictly between $i$ and $j$. Off $O$, by splitting, $|Y-Y^{(i)}|\le\sum_{j\in A_i}(M_j+M_j^{(i)})$, with the envelopes (4.1). On $O$ use $Y\le N$. This costs $O(n\cdot n^2\cdot n^{-9/2})=o(1)$ in all, as there are at most $Cn$ pieces.
For $i,j$ in the same arm let $\operatorname{dist}(i,j)$ be the number of cells between them. By Lemma 9 and Hölder with exponents 6 and 3, the terms of the arm of $i$ contribute at most
$$
C\sum_je^{-c\operatorname{dist}(i,j)^{1/16}}q_j
$$
to $\|Y-Y^{(i)}\|_2$, with absolute constants. Square and sum over $i$. *Same arm:* by Cauchy–Schwarz at most $C\sum_jq_j^2$, since $\sum_{d\ge0}e^{-cd^{1/16}}<\infty$. *Other arms, or $i$ not a cell:* the influence of $i$ on the arm of $j$ is at most $Ce^{-c(d_i^{1/16}+d_j^{1/16})}q_j$, where $d_j$ is the distance of $j$ from the end of its arm that faces $i$, and $d_i$ the same for $i$ ($0$ if $i$ is not a cell). The sum of squares is at most $C_f\max_jq_j^2=o(n)$, by (3.2).
Finally $q_j^2\le\frac2Ky(R_j)$, by Lemma 2. $\square$

## 10. The bins that are not counted

**Proposition 2.** $\|\mathcal R\|_2=o(\sqrt n)$.

$\mathcal R$ is the number of bins (of a maximizing $S$) with first observation outside the counted cells, minus $\sum m_{J_k}$. There are at most $C_f$ parts. All bounds hold for all best histograms $S$ with the extreme count.

1. **Zero intervals:** no observation.
2. **Cores and critical ends:** at most $y\le C\Lambda^2$ expected observations. Norm $O(\log^2n)$.
3. **Bottom pieces** $[\alpha,y_0]$: norm $C\sqrt{nP([\alpha,y_0])}=o(\sqrt n)$ by section 4. **Remnants:** norm $C\sup q=o(\sqrt n)$, by (4.1) and (3.2).
4. **$E\setminus E_0$.** Fill it with cells. By Lemma 2, $|\Delta\log f|\ge cK/q$ on a tame cell and $\ge c(\kappa_0)$ on a Low cell. So by (4.1) each cell has an envelope of norm $Cq\le C(1+q^2)|\Delta\log f|$. By Lemma 1 the sum is at most $C\,n^{0.42}\log n$.
5. **From $\beta'$ to $\zeta$.** This part is empty in case (ii) and at bottoms. Let $|f'|\in[2^i,2^{i+1})$, $i\ge-C_f$, and let $y$ be the start of the first cell in this level. The remaining length is $t(y)<\omega\ell(y)$. Later cells of the level with $f\ge2^{-k}f(y)$ have $\ell\ge c2^{-k/3}\ell(y)$, and $f<2^{-k}f(y)$ is possible only for $t\le C2^{-100k}t(y)$, as $L=0$. So the level has at most $\sum_kC\omega2^{-100k+k/3}\le C\omega$ cells. By (i) in Lemma 1 $q\le C_fn^{1/3}2^{-i/4}$ in this level. The sum of the norms is at most $C_f\,\omega\,n^{1/3}$.
6. **Flat intervals:** Lemma 10. $\square$

**Lemma 10 (flat intervals).** Let $J=(a,b)$ be a maximal flat interval in $G$, $f=c$ on $J$. For all best histograms $S$ with the extreme count, uniformly, the number of bins with first observation in $J$ differs from $m_J$ by a variable of $L^2$ norm $o(\sqrt n)$. This holds for every density $f$ for which $J$ is maximal, for the Poisson model and for fixed $n$.

*Proof.* **Step 0: knots near $a$ and $b$.** *If $f$ is not constant a.e. on an interval $I_1$, then with probability tending to 1 no bin contains $I_1$.* The distance on $I_1$ (sup norm) of the distribution function $F$ from all affine functions is some $\kappa>0$. So for each bin $\supset I_1$ some $p\in I_1$ has $D(p)\ge\kappa n$, while $d(p)\le4\sup|W|=O_P(\sqrt n)$. (This includes bins that are unbounded on one side, with constant chords. A bin that is unbounded on both sides costs 0 and is not best, since a long bounded bin costs less than 0.)
So for fixed $\delta$ no bin contains $[a-\delta,a+\delta]$, up to probability $o(1)$. Let $l$ be the last knot $\le a$ and $r$ the next one. If $r-a\le a-l$ then $r-a\le\delta$; put $k_a=r$, $I_a=0$. Otherwise $a-l\le\delta$; put $k_a=l$ and $I_a=n\int_l^a(f-c)$. Define $k_b,I_b$ in the same way at $b$. (If $a$ is an end of $D$, the first knot serves.) All knots strictly between $k_a$ and $k_b$ are in $J$.

**Step 1: $I_a,I_b$ are small.** Let $k_a=l$ and let $h$ be the length of the bin $[l,r)$. *If $r\le b$*, then $y(l,x)=I_a+nc(x-l)$ for $x\in[a,r]$, so at the cut point $a$ $D=|I_a|\frac{r-a}h\ge\frac12|I_a|$. *If $r>b$*, then the bin covers $J$, so $r=k_b$ (for $\delta<\frac18|J|$) and $D=|I_a(1-\frac{a-l}h)-\frac{a-l}hI_b|\ge\frac34|I_a|-\frac14|I_b|$. The same holds at $b$. Add the two. In all cases $D\le d$ and (2.3) give
$$
\tfrac12(|I_a|+|I_b|)\le2|W(l,a)|+2\tfrac{a-l}{h}|W(l,r)|+\text{the same at }b .
$$
$W/\sqrt n$ converges to a continuous process. So for each $\epsilon'>0$ the right side is at most $\epsilon'\sqrt n$ with probability at least $1-\epsilon'$, if $\delta$ is small and $n\ge n(\delta)$. (If $h\ge\sqrt\delta$, the fraction is at most $\sqrt\delta$. Otherwise both terms are oscillations over $2\sqrt\delta$.) Let $\iota=\max(|I_a|,|I_b|)$.

**Step 2: the polygon is nearly straight.** Let $w(x)=N(k_a,x)-nc(x-k_a)$ on the graph, and $\bar u$ the polygon through the knots $(k,w(k))$ from $k_a$ to $k_b$. **Claim:** $|\bar u-\text{chord}(k_a,k_b)|\le5\iota$.
A bin with $k_a$ as left end has $y=I_a+nch$. By (2.1) its cost is
$$
\frac{w^2}h-2I_a\frac wh-n^2c^2h-2ncI_a,
$$
with $w$ the increment. The same at $k_b$, and without $I$ for the inner bins. So up to a constant the cost of a chain from $k_a$ to $k_b$ is $\int(\bar u')^2-2I_as_1-2I_bs_3$, where $s_1,s_3$ are the slopes of the first and the last bin. The inner bins lie on a straight line: otherwise one bin would replace them with a gain. Let $r,r'$ be the first and the last knot strictly between.

* *Remove all knots between $k_a$ and $r'$*, if $r<r'$. With $h_1=r-k_a$, $h_2=r'-r$ and $\beta$ the difference of the two slopes, no gain means $\frac{h_1h_2}{h_1+h_2}\beta^2\le2|I_a|\frac{h_2}{h_1+h_2}|\beta|$. So the distance of $\bar u(r)$ from the chord$(k_a,r')$ is $\frac{h_1h_2}{h_1+h_2}|\beta|\le2\iota$. In the same way at $r'$.
* *Remove all knots.* Let $v_1,v_2$ be the distances of $\bar u(r)$, $\bar u(r')$ from the chord$(k_a,k_b)$, and $h_3=k_b-r'$. No gain means
$$
\frac{v_1^2-2\iota v_1}{h_1}+\frac{v_2^2-2\iota v_2}{h_3}\le0 .
$$
Let $h_1\le h_3$. As $v^2-2\iota v\ge-\iota^2$, $v_1^2-2\iota v_1\le\iota^2$ and $v_1\le(1+\sqrt2)\iota$. By the first item $\bar u(r')$ is within $2\iota$ of the chord$(r,k_b)$, which at $r'$ is within $v_1$ of the chord$(k_a,k_b)$. So $v_2\le5\iota$. If $r=r'$, then $v_1=v_2\le2\iota$ directly.

By steps 0 and 1 the ends $k_a,k_b$ are within $\delta$ of $J$ and $w$ changes by $o(\sqrt n)$ between $k_a$ and $a$, and between $b$ and $k_b$. So on $J\cap[k_a,k_b]$ $\bar u$ is within $\epsilon''\sqrt n$ of the chord $\bar\lambda$ of $w$ over $J$, with probability at least $1-\epsilon''$, for small $\delta$ and large $n$.

**Step 3: counts.** *Least count.* If there were more than one bin between $r$ and $r'$, one bin would have the same cost and fewer bins. So at most 4 bins start in $J\cap[k_a,k_b]$, and $m_J^-\le1$.
*Greatest count.* Relative to a chord of slope $N/h-nc$ the path $w$ falls strictly in the gaps between observations, in each occupied bin, and jumps up at observations. At a point in a gap where $w=\bar u$ inside a bin, a cut has $d=0$. So it does not raise the cost, and both parts are occupied, since $w-\bar u$ cannot return to 0 without a jump. So all down-crossings of $\bar u$ by $w$ in $J\cap[k_a,k_b]$ are knots, and the number of bins that start there is the number of up-crossings, up to 4. In the same way $m_J^+$ is the number of up-crossings of $\bar\lambda$, up to 2.
In $J\setminus[k_a,k_b]$, of length at most $2\delta$, at most $C\sqrt{n\delta}$ bins start, in $L^3$, by section 4.
$\bar u$ consists of at most three lines. Let $\theta_0>0$. The lines over intervals shorter than $\theta_0|J|$: there $w$ has at most $C\theta_0^{1/6}\sqrt n$ up-crossings in $L^3$ (the maximum of the envelopes of $1/\theta_0$ fixed intervals of length $2\theta_0|J|$). The others have slopes $O_P(\sqrt n)$ for fixed $\theta_0$. For these `SharpCount.unit_tube` says: for $\delta'>0$ there is $a'$ such that, with probability at least $1-\delta'$ for large $n$, for *all* curves $u$ of energy at most 1 at once, the number of up-crossings divided by $\sqrt n$ is within $\delta'$ of $\int\operatorname{tri}_{a'}(w/\sqrt n-u)$. (Divide $J$ into a fixed number of parts to have energy at most 1. The theorem is for Poisson samples. For fixed $n$ the data in a part of probability at most $\frac12$ have a law with a bounded density with respect to the Poisson one, see section 11, so events of small probability stay so.) The integral changes by at most $\epsilon''/a'^2$ if $u$ moves by $\epsilon''$. So the two numbers of up-crossings differ by $o_P(\sqrt n)$, if $\theta_0$, then $\delta'$, then $\epsilon''$ are small.
The difference is $o_P(\sqrt n)$ and bounded in $L^3$ by $C\sqrt n$. So its $L^2$ norm is $o(\sqrt n)$. $\square$

## 11. Proof of Theorem 1 and of Corollary 2

**Theorem 1.** Given $\varepsilon'>0$ choose in each curved piece one window, so large that the arms are "near" the special points and have total probability at most $\varepsilon'$. Then `slopeMass f` minus the probability of the windows is at most $\varepsilon'$. By (9.1) and Propositions 1 and 2, $\operatorname{Var}\Delta_G\le2\operatorname{Var}Y+2\|\mathcal R\|_2^2\le2C\,nP(G\cap\{f'\ne0\})+o(n)$. Sum over the finitely many gaps: $2C\varepsilon'n+o(n)$. $C$ does not depend on the windows. Take $\varepsilon'=\min(\varepsilon,\varepsilon/(4C))$. $\blacksquare$

**The defect at the window ends.** Let $T=m-\sum_im_{[u_i,w_i)}-\sum_im_{G_i}$, in the Poisson model. Each window end $x$ is an inner point of a curved piece $U$. Fill $U$ with cells from its bottom to its top, as in section 4. On compact parts of $U$ all cells near $x$ are tame with $q\asymp n^{1/3}$, and there are at least $c\,n^{1/3}$ of them on both sides of $x$ within any fixed distance. By Lemma 5 a decoupled unit gives the same knot in the whole problem and in the problem cut at the window ends (off the event of section 7). So outside of the two nearest decoupled units around each $x$ the counts agree. By Lemma 9 and (4.1)
$$
T=T'+T'',\qquad\|T'\|_2\le C_fn^{1/3},\qquad T''=0\text{ off an event of probability }C(e^{-n^{c}}+n^{-9}),
$$
where $T'$ is a function of the data within $n^{-1/4}$ of the window ends.

**Corollary 2, Poisson model.** The statistic is $\sum_i\Delta_{G_i}+T$. Its variance is at most $2\varepsilon n+o(n)$.

**Corollary 2, fixed $n$, windows present.** $Z=\sum\Delta_{G_i}$ depends on the data outside the windows only. We may assume $\varepsilon\le\frac12$`slopeMass f`, so the windows have probability at least $c_1=\frac12$`slopeMass f`. Given $N=n$ the law of the data outside the windows has a density with respect to the Poisson one, at most
$$
\sup_k\frac{\Pr(\text{Poisson}(c_1'n)=n-k)}{\Pr(\text{Poisson}(n)=n)}\le Cc_1^{-1/2},\qquad c_1'\ge c_1 .
$$
So $\mathbb E[(Z-\mathbb EZ)^2\mid N=n]\le Cc_1^{-1/2}\operatorname{Var}Z$, which bounds the conditional variance. The same argument (data of probability $o(1)$) gives $\mathbb E[T'^2\mid N=n]\le C_fn^{2/3}$, and $T''$ contributes at most $C\sqrt n\cdot n^2(e^{-n^c}+n^{-9})$. This is `RestSmallFor` with $C_f\varepsilon$, so with $\varepsilon$.

**Fixed $n$, no window.** Then `slopeMass f` $=0$, all observations are in the flat intervals, $M=0$, $G_0=D$, and Lemma 10 for fixed $n$ gives $\|m-\sum m_{J_k}\|_2=o(\sqrt n)$. $\blacksquare$

**Independence, precisely.** What is added up is: $\sum_i\Delta_{G_i}$ (independent summands), the window counts $m_{[u_i,w_i)}$ and the flat counts $m_{J_k}$ (functions of disjoint data, so independent of each other in the Poisson model), and $T$, which is small in $L^2$. $\Delta_G$ is *not* independent of the flat counts in $G$. This is not needed, as its variance is at most $\varepsilon n$.

## 12. The interface `ArmSmall` and the new Lean theorems

`RestInterface.lean` splits `RestSmall` into `ArmSmall`, `WindowClose`, `FlatClose`. Here is what the note says about them.

**`ArmSmall` as written is false.** It asks for $Y,E$, functions of the data in a set $O$ with $P(O)\le\frac12$, with $|\text{inside}(I,s)-Y|\le E$ for **almost every** sample and $\mathbb EE^2\le\delta n$. Take $D=[0,1]$, $f=\frac34(1+4(x-\frac12)^2)$, the end $\frac12+$ and an arm $I=[\frac12,c]$. Fix typical data in $O$. With typical data outside of $O$ about $C_In^{2/3}$ bins lie in $I$. With positive probability all other observations are in one tiny interval near $0$. (If $O$ meets each neighbourhood of $0$, use another place outside of $O$.) Then the last bin that starts there has a height far above $f$, it is cheapest to make it longer, and it covers $I$: extending a bin of height $H$ (divided by $n$) and mean $\bar f$ over places with density $f$ lowers the cost if $|H-\bar f|>|f-\bar f|$. So $\text{inside}(I,s)=0$. Both cases have the same $Y,E$, so $E\ge\frac12C_In^{2/3}$ on typical data, which contradicts $\mathbb EE^2\le\delta n$. This is an argument in outline and not a written-out proof. A run with $n=1500$, $c=\frac34$ agrees with it: four samples had 7, 7, 9, 4 bins in $I$, and 0 in all four cases after the other observations were moved to $[0.05,0.051]$.

**Repair.** Only $Y$ has to be a function of the data in $O$ (its variance is needed in the Poisson model). The error should be a function of the whole sample, with its moment taken for fixed $n$, as in `Close`:
```lean
def SmallArm' (f : ℝ → ℝ) (D : Set ℝ) (count : ∀ n : ℕ, (Fin n → ℝ) → ℕ) (I : Set ℝ) (δ : ℝ) : Prop :=
  ∃ O : Set ℝ, MeasurableSet O ∧ (law f).real O ≤ 1 / 2 ∧ ∀ᶠ n : ℕ in atTop, ∃ Y : Batch → ℝ,
    Measurable[countField O] Y ∧ MemLp Y 2 (poissonSample (law f) n) ∧
    Var[Y; poissonSample (law f) n] ≤ δ * n ∧ Close f D count I δ n (fun X => Y (draw n X))
```
This compiles. An assembly that uses $E$ only through `Close` is not affected.

**Proposition 3.** The repaired `ArmSmall` holds, for all short arms.

*Proof.* Let $I$ be the arm from $z$ to $c$ and $O$ the arm from $z$ to a point $c^+$ beyond $c$ in the same curved piece, with $P(O)\le\frac12$ and $C\,P(O)\le\frac\delta2$. Let $Y$ be (9.1) for the separate problem on $O$, with the counted cells in $I$ only. Proposition 1 holds for it with the same proof, so $\operatorname{Var}Y\le\delta n$ for large $n$.
*The error.* The sample has fixed size $n$, and "decoupled" refers to the guards on the whole line. Let $x_1$ be the first decoupled unit in $I$ from the special point, $x_2$ the last one in $I$ before $c$, $x_3$ the first one between $c$ and $c^+$. The best histograms of the whole problem and those of the problem on $O$ have common knots in these three units. Between $x_1$ and $x_2$ both have the extreme count, so the numbers agree. Let $E$ be the sum of the envelopes of the parts of section 10 in $I$, of the cells from the special point to $x_1$ and from $x_2$ to $x_3$, plus 2 for bins cut at $z$ and $c$. If (c) fails or one of the three units does not exist, let $E=n$. So $|\text{inside}(I,s)-Y|\le E$ always.
*Its norm.* If Lemma 9 holds for fixed $n$, then with (4.1), (3.2) and Proposition 2, $\|E\|_2\le C_f\max q+o(\sqrt n)=o(\sqrt n)$. The envelopes, the inner events and the truncated guards use data of probability at most $\frac12$, whose law given $N=n$ has a bounded density with respect to the Poisson one (section 11). So only the guards at a large distance are left. For the left guard with $y(l,y)\le\frac n2$ the same argument applies. Let $y(l,y)>\frac n2$, that is $v>\frac n{2N}$, and let $l$ be at least $d$ cells away. By the proof of Lemma 3, $u+v\ge cd^{1/3}$. A violation means
$$
\sup|W|\ge\tfrac12\sqrt N(u+v),\qquad\frac1n\bigl(\sqrt N(u+v)\bigr)^2\ge\frac Nn\,v\,(u+v)\ge\tfrac12c\,d^{1/3},
$$
so by the inequality of Dvoretzky, Kiefer and Wolfowitz its probability is at most $Ce^{-cd^{1/3}}$. The last part of the right guard and (8.2) are treated in the same way: there the bound is at least $c\,y$ with $y>\frac n2$, and the probability is at most $Ce^{-cn}$. $\square$

`WindowClose` follows in the same way: $E$ is the sum of the envelopes between the nearest decoupled units on both sides of $u$ and of $w$, and $E=n$ on the exceptional event, with $\|E\|_2\le C_fn^{1/3}$. `FlatClose` is Lemma 10, or Theorem B of flat-rayleigh.md.

**The other new Lean theorems.**

* `Tails.cut_arm` and `Tails.no_cross` hold with probability $1-\delta$ for fixed $\delta$, and use `LogShape`. The exceptional event would add $\delta n^2$ to a second moment, so they give convergence in probability and not a variance. Lemma 7 is the version with probability $1-n^{-9}$, for `Shape`. Its proof does not use `CriticalCross.no_bin`.
* `Profile.block_goal` is the count statement for regions with bounded $\lambda$. Its start condition asks for $\sqrt n\log n$ expected observations before the first block, which is not allowed for a variance bound. Lemma 8 has the local guard (8.2) instead. The steps "isolate" and `exchange` in `ProfileBlockKnot` are the same comparisons.
* `few_goal` bounds means. Section 10 needs $L^2$ and gets it from envelopes.
* `window_goal`, `Tails.tail_goal`: not needed.
* `Force.forced_knot`, `shape_prob_unif`, `Efron.efron_stein`, `Glue`, `Splits`, `SharpCount.unit_tube`: used as they are.

## 13. Quoted, new, checked, open

**Quoted.** (Q1) [V, section 2]: extreme counts of limiting minimizers are the limits of near-best counts. (Q2) [V, Lemma 1], envelopes. In Lean: `poisson_window_cdf` and `Envelope`, for bounded densities on $[0,1]$ so far. (Q3) `forced_knot`, `forced_knot_anti`. (Q4) `shape_prob_unif`. (Q5) `unit_tube`. (Q6) Efron–Stein. (Q7) $W/\sqrt n$ converges to a process with continuous paths, uniformly on the line. Lemma 8 is [T, Lemma 4], written out again.

**New** (so read these first as a referee): Lemma 1 with the exponents, Lemma 3 (2), the step with $v$ in Lemma 4, Lemma 6, the claim $5\iota$ in Lemma 10, the use of a maximum in (9.1).

**Numerical checks** (random instances, one run each). They test the inequalities, they prove nothing.

| Statement | Instances | Claimed | Seen |
|---|---:|---|---|
| Lemma 4, $\min_{\text{inst}}\max_iD(p_i)/\Phi_s$, wild $f$ on the left | 4000 | $\ge0.125$ | 0.171 |
| Lemma 6, $\Gamma/H^3$, wild $f$ on both sides | 4000 | $\ge0.0078$ | 0.0090 |
| Lemma 10, distance from the chord divided by $\iota$, exact cheapest chains | 3000 | $\le5$ | 1.97 |
| Lemma 3 (2), $C_1$ for six kinds of arms, $n=10^8,10^{11},10^{14}$, $K=6$, $\kappa_0=40$, $\eta=0.02$, up to 4000 cells | 90 | bounded in $n$ | 3.2 to 3.7 |
| $\operatorname{Var}m/n$ on $[0,1]$ for $n=200,800,1600$: $f\propto x^2$ | 314 to 400 samples | bounded | 0.067, 0.039, 0.035 |
| same, $f\propto1-\sqrt x$ | 249 to 400 | bounded | 0.062, 0.042, 0.034 |
| same, $f\propto x^{-1/2}$ | 301 to 400 | bounded | 0.072, 0.046, 0.042 |
| same, $f\propto1+x^4$ | 272 to 400 | bounded | 0.034, 0.025, 0.022 |

The last four rows use Poisson samples and cheapest chains with knots at observations only (both counts allowed), not in gaps.

**Open.** No gap in the argument is known to me. The constants $K$, $\kappa_0$ are astronomically large, so nothing is said about moderate $n$. Not covered: densities outside `Shape`.

## 14. Lean plan

Estimates are lines of Lean as guessed from the text. In this project the true number was 1.2 to 2.1 times the guess.

| File | Content | Reuse | Guess |
|---|---|---|---:|
| 1 `GapDefs` | `NearOn`, `gapLo`, `gapHi`, agreement with `winLo`, `winHi` on bounded $G$ with $f\in L^2$, measurability, splitting at a common knot, (2.1), (2.2), $D\le d$ | `FreeCuts.loss`, `IsHist`, `GapCore.IsCore.move`, `Splits.winCounts_split`, `BlockCost.split_gain` | 700 |
| 2 `Deviate` | (a), (b), (c) for the Poisson process and any atomless law | `Guards.Chain.max`, `cone_tail` | 300 |
| 3 `ArmEnds` | Lemma 1, $\sup N$, bottom pieces, `IsEnd` to arm coordinates, choice of the windows | `SparseEndsLimit.near_end`, `one_le_lim`, `slow_or_light`, `SparseEndsChart` | 900 |
| 4 `ArmCells` | Greedy cells, Lemma 2 | none | 450 |
| 5 `RowGuard` | Lemma 3. Part (2) is a statement on two sequences, prove it first | file 2 | 500 |
| 6 `LongBin` | Lemma 4 (algebra on one convex function), Lemma 5, transport of the shape event | `forced_knot`, `forced_knot_anti`, `shape_prob_unif`, `PointsLaw.move_law` | 700 |
| 7 `TopCuts` | Lemmas 6 and 7 | `CriticalCross.no_bin`, file 2 | 350 |
| 8 `Isolated` | Lemma 8 and its probabilities | `ProfileBlockKnot.exchange`, `isolate`, `SparseDetMoves.not_late` as patterns | 550 |
| 9 `CellEnvelope` | (4.1) for unbounded $f$, only the density on $J$ matters | `poisson_window_cdf`, `Charge.UpSet`, `EnvelopeCurve.exists_upSet_of` | 450 |
| 10 `RowVariance` | Lemma 9, Proposition 1 | `RunProb.run_prob_two`, `efron_stein`, `Glue.efron_stein_blocks`, `field_iIndep`, pattern of `DefectVar.row_variance` | 800 |
| 11 `Uncounted` | Items 1 to 5 of Proposition 2 | files 4, 9 | 350 |
| 12 `FlatRest` | Lemma 10 | `SharpCount.unit_tube`. **Not needed** if Theorem B of flat-rayleigh.md (`FlatCompare`) is done | 900 |
| 13 `GapSmall` | Theorem 1 | all. Alternatively the repaired `ArmSmall` and `WindowClose` by Proposition 3 | 250 |
| 14 `WindowEnds` | Defect $T$, fixed $n$, `RestSmall` | `Defect.point_defect`, `Transfer.defect_transfer` | 400 |
| | **Sum** | | **7600** |

So 9,000 to 16,000 lines are realistic, and 8,000 to 14,000 without file 12. Files 2, 4, 5, 6, 7, 8, 9, 12 can start at once and do not depend on each other, except for the definitions in file 1 and (a) to (c).

**Order by risk.** File 10 (bookkeeping for many arms, two samples) and file 12 (random lines) are the hardest. File 3 is long and easy. A cheaper first goal: densities without critical ends. Then file 8, Lemma 7 and the groups in file 10 are not needed, about 900 lines less. A second one: densities without flat intervals, without file 12.

**Interfaces to fix first.**

```lean
/-- Lemma 4 and 5: a unit forces a knot in every problem on an interval that contains the cell. -/
def UnitGoal : Prop := ∃ (K κ₀ p : ℝ), 0 < p ∧ ∀ (f : ℝ → ℝ) (y β : ℝ) (n : ℕ), IsArm f y β →
  κ₀ ≤ armSize f n y → TameAt f n K y β → ∃ (E : Set Batch) (τ : Batch → ℝ),
    MeasurableSet[countField (cellCore f n K y)] E ∧ p ≤ (poissonSample (law f) n).real E ∧
    ∀ w ∈ E, LeftGuard f n y w → RightGuard f n K y β w →
      ∀ G, G.OrdConnected → cellCore f n K y ⊆ G → StaysBelow f n G w (cellCore f n K y) β →
        ForcedAt f n G w (τ w)

/-- Lemma 3 (2), for two sequences: q the scales, a the allowed deviations. -/
def RowSumGoal (C₁ : ℝ) : Prop := ∀ η b : ℝ, 0 < η → 0 < b → ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ q : ℕ → ℝ, (∀ d, 0 < q d) →
  (∀ d, q d ≤ 3 * q 0) → ∀ k, ∑ d ∈ Finset.range k, 4 * (√K * b * (1+d)^(1/8:ℝ)) * q d ≤
    C₁ * √K * b * q 0 + η * ∑ d ∈ Finset.range k, K^2 * q d ^ 2 * ∑ i ∈ Finset.range (d+1), (q i)⁻¹

/-- Lemma 9 with (4.1) and Efron-Stein, for one gap. -/
def RowVarianceGoal : Prop := ∃ C : ℝ, ∀ f D, Shape f → IsDomain f D → ∀ G, IsGap f D G →
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, Var[counted f G n; poissonSample (law f) n] ≤
    C * n * (law f).real (G ∩ {x | deriv f x ≠ 0}) + δ * n
```

`StaysBelow` says that no bin of a best histogram that meets the cell ends beyond the top of the arm. `ForcedAt` says that every best histogram on $G$ has the knot $\tau$ with the left count. In `RowSumGoal` $\eta c_2$ is written as $\eta$, and the theorem is that it holds for some absolute $C_1$. This statement compiles. The other two are sketches: `IsArm`, `TameAt`, `cellCore`, `LeftGuard`, `RightGuard`, `counted`, `IsGap` are to be defined as in sections 3 to 9.
