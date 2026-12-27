# A common downside bound for the parameter triangles

Use the [point test](knot-test.md) with its full continuous lower
maximum $A$, coupled two-state upper maximum $U$, and
$H=A+z-U-th^2/12-10^{-7}$. In floor coordinates take
$$
 T=512,\quad h=1/64,\quad K=14,\quad q=0.225,\quad z=0.3.
$$

**Claim.** Uniformly for $1.94\le t\le2.03$ and
$0.09\le s=\lambda/t\le0.15$,
$$
 E(-2.5-H)_+\le 10^{-5}.
$$
Here and below a uniform bound means the same bound for each fixed
parameter. For a test of a whole region under a null asserting the
existence of one bad parameter, one may fix such a witness before
sampling. There is no union over the region.

The proof keeps the signs of the two endpoint perturbations. Opposite
signs can add to the square of the noise increment but cancel from the
linear term. The loss from varying the lengths can then be controlled
by summing a geometric series over paths.

## Signed interior estimates

Use $D_i,D,Z,Y,N_{ij}$ as in the point test, with
$Y=Z-tl^3/12$. Write $B=1.029$, so
$\beta_l=T/(T-l+h)<B$. Compare an upper lattice edge against the
grid edge with the same indices in the lower path. Write $a,b$ for
the signed changes in ordinates from grid levels to the chosen upper
states and $u$ for the grid increment. Completing the square gives
$$
 \frac{\beta_l(1-q)(u+b-a)^2-u^2}{tl}
 \le \frac{(1-q)(b-a)^2}{tl(q-(l-h)/T)}
 \le 1.8(b-a)^2 .
$$
The denominator in the middle coefficient increases on $1\le l\le14$,
so the last bound follows at $l=1,t=1.94$. The cross term changes by
$-\beta_l l(a+b)$ apart from the extra multiplier on $Y$.
Set $d=0.84$ and
$$
 r(l)=\max_{0\le x\le 2d}(Blx-1.8x^2).
$$
Since $(b-a)^2=2(a^2+b^2)-(a+b)^2$, the combined noise and cross
changes, apart from that multiplier, are at most
$$
 3.6(D_i^2+D_j^2)+r(l)+2Bl(D-d)_+ .
$$
Indeed $|a+b|\le 2D$, and clipping this absolute value at $2d$
reduces the linear term by at most the final allowance and can only
improve the negative quadratic. The price difference is
$s-\beta_l(s-q/t)\le Bq/t<0.120$, even when the tilted price is
negative.

Let $P$ be the maximum of
$$
 \frac1T\left(7.2\sum_{i\text{ visited}}D_i^2+
                    \sum_{\text{edges}} r(l)\right)
$$
over all lattice paths in the block with lengths in $[1,14]$, allowing
any starting and ending vertices. This covers every retained interior
path in the comparison. A visited vertex contributes to at most two
edges.

## Summing over lengths

Cell excursions are independent across cells. The two excursions
within a cell need not be independent. At exponent $4(7.2)$ the
exponential moment of $D_i^2$ is at most
$2/\sqrt{1-2(28.8)/64}<6.33=:M$. We have
$$
 \rho=M\sum_{j=64}^{896}
   \exp\{4[r(j/64)-1.54j/64]\}<0.84 .
$$
For $1\le l\le6$, use the unrestricted quadratic maximum
$B^2l^2/7.2$ and its chord from one to six to bound
$r(l)-1.54l\le-1.39-0.50(l-1)$. Above six the maximum is at
$2d$, so $r(l)-1.54l\le-2.43-0.18(14-l)$. Extending both geometric
series to infinity gives
$$
 M\left(\frac{e^{-5.56}}{1-e^{-0.50/16}}
       +\frac{e^{-9.72}}{1-e^{-0.18/16}}\right)<0.84.
$$
These inequalities can also be checked using degree-20 positive
Taylor lower bounds on $e^x$ for the numerators' reciprocals and
$1-e^{-x}\ge x-x^2/2$ for the denominators.

For any fixed path of $m$ edges its exponential moment after subtracting
$1.54$ times its length in the exponent before multiplication by four
is at most the product of the corresponding length weights times
one extra factor $M$. Sum over at most 32769 starts and all length
lists, dropping the total length constraint after using that the
subtracted length is at most $T$. Markov's inequality gives
$$
 \Pr(P>x)\le\frac{32769M}{1-0.84}e^{-4T(x-1.54)} .
$$
In particular $E(P-1.56)_+<10^{-12}$.

## Completing the comparison

Use the end fills from the point test, discarding at most two edges.
Keep $Q,C$ there and replace its $R$ by
$$
 R=\max_{ij}(Z-0.095l^3+0.80N_{ij})_+ .
$$
A discarded upper edge before the multiplier and shift is bounded
by $R+28D+3.2D^2+0.03$, since $2(1-q)/t<0.80$ and
$q/t-s<0.03$. Fills have negative score at most $C+15(2.03/3+0.15)$
per end. As in the point test the total shift cost after subtracting
$z$ is below $0.009$ per length. Thus
$$
\begin{aligned}
 -H\le{}&P+2B(D-d)_++0.029Q+0.120+0.009+0.00005\\
 &+\frac{2}{512}\left[B(R+28D+3.2D^2+0.03)
                         +C+15(2.03/3+0.15)\right].
\end{aligned}
$$
At $(P,D,Q,R,C)=(1.56,0.84,6.5,64,32)$ this is below $2.42$.
The point test's tails still apply: $0.95/6<1.94/12$ and
$(1-2(0.55)(0.80))^{-1/2}<3$. In detail, the excess expectations
for $D,D^2$ are at most $65538e^{-32d^2}$ divided by $64d$ and
32 respectively. Those for $Q,R,C$ are at most
$$
 \frac{e^{512(5.9-0.95(6.5))}}{0.95(512)},\qquad
 \frac{9\cdot10^7e^{-0.55(64)}}{0.55},\qquad
 \frac{2000e^{-32^2/40}}{32/20}.
$$
Applying the displayed coefficients gives total expected excess below
$10^{-5}$, as claimed.
