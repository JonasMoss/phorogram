### Narrow floors at every price

**Computer-assisted.** The [narrow-floor checker](../sim/homogeneous/check-narrow-scan.py)
proves the additional rectangles in §7. An independent AI agent checked
the proof and reproduced the bounds. No human has read this.

Use the [window scan and gap argument](bin-response.md#3-small-floors-via-a-scan-at-two-lengths)
with $M+1$ blocks per window of length $D$. In each of the first
$M$ blocks use all starts of a $k$-cell interval within $b$ cells.
Keep the interval of largest absolute standardised increment and fill
the gaps with single bins. The last block gives clearance, so the
construction works for $\delta\le kD/[b(M+1)]$. Write $H$ for the
mean square of the winning standardised increment.

**A sharper joint tail.** For correlation $r$ between two standard
normals $X,Y$ put
$$
 c=\sqrt{2z/(1+r)},\quad h=\sqrt{(1-r)/(1+r)},\quad
 a=ch/\sqrt{1+h^2},\qquad R(x)=\bar\Phi(x)/\varphi(x).
$$
Using the independent standardised sum and difference,
$$
 P(X>\sqrt z,Y>\sqrt z)
 =2\int_0^\infty \varphi(v)\bar\Phi(c+hv)\,dv
 \le\frac{e^{-c^2/2}R(c)R(a)}{\pi\sqrt{1+h^2}} .
$$
Indeed replace the decreasing $R(c+hv)$ by $R(c)$, then complete the
square. Pairing opposite quadrants gives the bound in the linked
scan multiplied by $cR(c)aR(a)$ for each signed correlation.

For $I_j=\int_0^\infty t^j e^{-xt-t^2/2}\,dt$ and $x>0$, integration
by parts gives $R(x)=I_0=1/(x+I_1/I_0)$ and
$I_j/I_{j-1}=j/(x+I_{j+1}/I_j)$ for $j\ge1$. Truncate after numerator
5 for a lower bound on the single tail and 6 for upper bounds on
the pair factors. The directions follow by setting the next positive
ratio to zero and reversing the inequality at each reciprocal.
The checker takes a Bonferroni lower bound within a block, uses
independence across blocks and sums the survival bound on
$z=j/16$, $1\le j\le768$, taking the maximum over higher thresholds
first.

**Gap noise.** The mean maximum of the $M$ squared standardised
whole-block increments is at most $2\log M+2$, by integrating
$\min(1,M e^{-z/2})$. By exchangeability the mean square in a losing
block, given the winning index, is at least
$1-(2\log M+2)/(M-1)$. For winning indices $i,j$ in successive windows,
the upper bound on gap length that includes both winning blocks is
$M+2+j-i$ blocks. All but two are complete losing or clearance blocks.
The two indices are independent uniform, and
$$
 E\frac{2}{M+2+j-i}
 =\frac{2}{M^2}\sum_{|s|<M}\frac{M-|s|}{M+2+s}
 \le\frac4{M+2}.
$$
Each fraction is at most $M/(M+2)$. Independent whole-block sign flips
cancel cross terms as in the linked proof. This gives a mean gap noise
of at least $G=(1-(2\log M+2)/(M-1))(1-4/(M+2))$.

The cross term has mean zero by symmetry. The cube calculation gives
bias at most $D^2/8$ per length in the limit, hence a limiting lower
mean score $(H+G-2\lambda)/D-D^2/8$. For top prices $p\le5$ use the
[linear stretch interpolation](#covering-the-low-prices) with the
stretch in the checker at $p$ and one at zero. For higher top prices
use the two score bounds $2.159-0.352\lambda$ through 5 and
$1.824-0.352\lambda$ from 5 to $p$. Since $2/D>0.352$ in these rows,
checking the right endpoint of each interval suffices. The last
rectangle reaches $8.35$, where the [large-price comparison](#large-prices-from-the-same-windows)
takes over.

