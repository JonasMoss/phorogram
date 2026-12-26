# Sharp leading price for disjoint short bins with real endpoints

[FastExtreme.lean](lean/Penalised/FastExtreme.lean) proves part of the
noise estimate in [How much to charge, §1](notes/width-optimal-price.md).
All names below are in `OracleCount.Penalised.Extreme`.

## What Lean proves

Take $n$ iid real observations of law $Q$. For a deterministic finite
catalogue $D$ of measurable sets put $m_I=nQ(I)>0$,
$Z_I=(N_I-m_I)/\sqrt{m_I}$ and $R=\sum_{I\in D}(Z_I^2-b^2)_+$.
The sets can overlap. For $b\ge1$ and $b/\sqrt{m_I}\le c\le1$,
`single` proves
$$
\mathbb E(Z_I^2-b^2)_+\le4\exp(-(1-c)b^2/2).
$$
The proof majorises the excess by $2(e^{bZ_I-b^2}+e^{-bZ_I-b^2})$
and applies the exponential moment bound to both terms. This controls
even very large scores without an upper truncation.

Take $L,H\ge1$, $d>0$, $0\le c<1$ and $|D|\le d e^{L/2}H$. Set
$$
b^2=\frac{L+2\log H+2\log L}{1-c}.
$$
Under the same minimum count condition $b/\sqrt{m_I}\le c$ throughout,
`catalogue` and `negligible` give
$$
\mathbb E R\le4d/L,\qquad
\Pr(R\ge\epsilon d)\le4/(\epsilon L),\qquad
R/d\to0\text{ in probability as }L\to\infty.
$$
For $0<c\le1/2$, `calibration` shows it suffices that
$c^2m_I\ge2(L+2\log H+2\log L)$ and gives
$b^2\le L+4\log H+4\log L+2cL$.

For any disjoint finite family $S$, choose cores $J(I)\subseteq I$
of positive mass in $D$. Suppose the two centred counts differ by at most
$\delta\sqrt{m_I}$ in absolute value. Then `rounded` proves, for $0\le a_I\le M$,
$$
\sum_{I\in S}a_I Z_I^2
\le (b+\delta)^2\sum_{I\in S}a_I+M(1+\delta/b)R.
$$
This holds on each sample, allowing adaptive bins, cores and weights.
Inward rounding makes the denominator change favourable. The cores are
distinct by disjointness. For histogram weights $a_I=\bar f_I^\alpha$
one can use $M=\|f\|_\infty^\alpha$ for bounded densities and $\alpha\ge0$.

## Application and remaining steps

The following scale comparison is on paper. Take $L=\Lambda=2\log(n^{-1/3}/w)$
and $d=(n/L)^{1/3}$. Since $1/w=d e^{L/2} L^{1/3}$, even a catalogue
of size $CL^k/w$ needs only $H=\max(1,CL^{k+1/3})$. If all core means
are at least $\kappa nw$ for fixed $\kappa>0$ and $nw/\log n\to\infty$,
we may take $c=C'\sqrt{L/(nw)}$ for sufficiently large fixed $C'$.
Thus $b^2=L+O(\log L+L\sqrt{L/(nw)})$. The coefficient of $L$ is one
even when $L$ diverges very slowly.

## Local rounding errors in Lean

[FastModulus.lean](lean/Penalised/FastModulus.lean) works with the project's
`Dens f g` hypothesis (a continuous representative on the unit interval,
with square-integrable derivative), $n\ge2$, and deterministic windows
$W=[p,q)\subseteq[0,1]$ of mass at most $1/2$. Write $m_W=nP(W)$,
$D(I)=N_I-nP(I)$ and
$$
u(m,x)=2\left(\sqrt{2(m+1)x}+2x/3\right).
$$

* `local_modulus` gives a measurable exceptional event of probability at
  most $Ce^{-x}$ for each $x\ge1$. Outside it, almost surely,
  $|D(I)|\le u(m_W,x)$ simultaneously for every half-open subinterval
  $I\subseteq W$. The proof transfers the depth-zero Poisson Bernstein
  event using the window sigma field and independence of the outside
  count. Padding to probability mass $1/n$ handles sparse windows.
* `rare_window` works for any measurable event of probability at most
  $Ce^{-x}$. On this event one integrable random variable bounds all
  $D(I)^2$ in the window almost surely. Its expectation is at most
  $(M+C)(m_W+1)e^{-x/2}$. This uses the fourth moment from
  [SharpRisk.Window](lean/SharpRisk/Window.lean) and Young's inequality.
* `rounding_cell` combines them. Fix a core $J=[a,b)\subseteq W$ and
  write $L=[p,a)$ and $U=[b,q)$. Almost surely for every $I=[l,r)$ with
  $p\le l\le a\le b\le r\le q$, either
  $|D(I)-D(J)|\le u(m_L,x)+u(m_U,x)$ or $D(I)^2\le R$.
  The same nonnegative $R$ works for all these intervals and satisfies
  $\mathbb E R\le B(m_W+1)e^{-x/2}$ for universal $B$.

For the application on paper, take $x=A\Lambda$ and endpoint strips of
length $O(\ell/\Lambda^4)$ around a bin of length comparable to $\ell$.
With density bounded above and away from zero, division by $\sqrt{m_I}$
gives $O_A(\Lambda^{-3/2}+\Lambda/\sqrt{n\ell})$ in the first case.
The second case costs $O(e^{-A\Lambda/2})$ in expected squared score
per core when $n\ell\ge1$. A positive-length core can occur at most once
in a disjoint selection.

## From the grid to arbitrary short bins

[FastGrid.lean](lean/Penalised/FastGrid.lean) proves `dyadic_grid`.
For $0<w$, $u\le1$ and integer $K\ge4$, at most $12K^2/w$ cells cover
all real bins of widths in $[w,u]$ on the unit interval. At scale $t$
the grid spacing is $t/K$. Store the left index and the difference
of the endpoint indices. Moving the left index up one and keeping
the right floor gives an inner core of length at least $t/2$.
Doubling $t$ halves the bound on the number of cells. The geometric
sum removes the number of scales from the final bound.

[FastShort.lean](lean/Penalised/FastShort.lean) proves `short_bins` and
`calibrated_short`. In addition to `Dens f g`, assume all CDF increments
divided by length are between $a>0$ and $A>0$ on $[0,1]$. Take $n\ge2$,
$3Au\le1/2$ and $v=naw/2\ge1$. Set
$$
x=L+2\log H+2\log L,\qquad b=\sqrt{x/(1-c)},\qquad
\delta=4\left(\sqrt{2A/(Ka)+1/v}\sqrt{2x}+\frac{2x}{3\sqrt v}\right).
$$
Assume $L,H\ge1$, $d>0$, $12K^2/w\le d e^{L/2} H$,
$b/\sqrt v\le c<1$, $c\ge0$ and $\delta\le b$.
There exists one integrable nonnegative $R$ such that almost surely,
simultaneously over every finite disjoint collection $S$ of half-open
bins of widths in $[w,u]$,
$$
\sum_{I\in S}(Z_I^2-(b+\delta)^2)_+\le R,\qquad
\mathbb E R\le C d/L,\qquad \Pr(R\ge\epsilon d)\le C/(\epsilon L)
\quad(\epsilon>0).
$$
Here $C=8+B(4A/a+1)$ with universal $B$. Each selected bin contains its
cell's core, so no two disjoint bins charge the same cell. The proof
adds the ordinary excess and the normalised exceptional cost per cell.
Both exponential factors equal $e^{-x/2}$. The lemma `weighted_short`
gives $\sum a_I Z_I^2\le (b+\delta)^2\sum a_I+MR$ for any weights in
$[0,M]$, including weights depending on the data.

### Asymptotic substitution on paper

With $L=\Lambda\to\infty$, $d=(n/L)^{1/3}$, choose
$K=\lceil L^4\rceil$, $H=12K^2L^{1/3}$, and $c=2\sqrt{L/v}$.
Then the cardinality condition is an equality. Under $nw/\log n\to\infty$
and $u\to0$, $c\to0$, $x/L\to1$ and $b/\sqrt v\le c$ eventually.
We have $\delta=O(L^{-3/2}+L/\sqrt{nw})=o(b)$, so
$$
(b+\delta)^2=L+O(\log L+L\sqrt{L/(nw)}).
$$
The explicit Lean bounds give $R/d\to0$ in mean and probability under
this substitution. The [touching-pair bound](PENALISED-PAIR-LEAN.md) is also proved in Lean.
The [long-bin bound](PENALISED-LONG-LEAN.md) is formalised as well. The [uniform noise theorem](PENALISED-GROUP-LEAN.md) combines these estimates. The [asymptotic calibration](PENALISED-SCALE-LEAN.md) supplies the uniform noise rate for
[fast-width stability](PENALISED-FAST-LEAN.md).

Run from the repository root

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedExtremeCheck.lean
lake env lean oracle/lean/PenalisedModulusCheck.lean
lake env lean oracle/lean/PenalisedShortCheck.lean
~~~
