### The cost of projecting the convex minorant

**Lemma (Paper).** Let $h>0$ again denote the step between slopes
as in the spacing cost $D(d)$. For $n=0,1,2$ and $0\le r<h/2$ put
$$
 p_n(z,r)=p_{h-2r,(nh+r)/(h-2r)}(z).
$$
Here the second subscript can be real. The proof by two support
lines works for any nonnegative shift of the exterior slopes.
The two $j$ factors are independent of $r$, since their arguments
before adding or subtracting the location variable are
$(z-h)/2-nh$. For any positive integer $m$, put $w=h/(2m)$. Then
$$
 \liminf_{L\to\infty} E V_L/L\ge V(d):=
 \sum_{n=0}^2 \int_0^d z(1-z/d)
 \left[nh\,p_n(z,0)+w\sum_{j=1}^{m-1}p_n(z,jw)\right]dz.
$$
An independent AI agent checked the proof. No human has read this.

On a bin $[a,b]$ of length $l$, expanding the variance of $S'$
in terms of its increments gives the double integral against
$\nu(dx)\nu(dy)$ of
$(\min(x,y)-a)(b-\max(x,y))/l$ within that bin. Indeed this is
$l$ times the covariance of the two step functions jumping at
$x,y$ under the uniform law on the bin. Keep just the diagonal,
which contributes
$$
 \int \frac{K(x)}{l(x)}\nu(\{x\})\,d\nu(x).
$$
At a cut take the ratio to be zero. For two points separated by
$z\le d$ the sum of their ratios is at least $z(1-z/d)$. In a
common bin this follows from $K(x)+K(y)\ge z(l-z)$. Otherwise
apply $p(1-p/l)\ge p(1-p/d)$ to each distance $p$ to the
intervening cut and sum.

As before integrate in slope coordinates. For a plateau of
$s\mapsto T_s$ of length $a_0$ its contribution to the diagonal
is its ratio times $a_0^2$. Equivalently integrate the ratio
against twice the distance to the **right** end of the plateau.
The same holds using the left end. This calculation also holds
off the plateaux, where the slope preimage has length zero.

Use the pairs in the definition of $D$. At the left outer slope
$s-nh$ use distance to the right end and at the right outer
slope $s+(n+1)h$ distance to the left end. Each outer slope is
used at most once in each direction. Average the two budgets,
cancelling the factor two. Both distances are at least $nh$,
and both exceed or equal $nh+r$ on
$$
 T_{s-nh}=T_{s+r}<T_{s+h-r}=T_{s+(n+1)h}.
$$
These events are nested as $r$ increases and have the same two
contacts whenever they occur. Charge $nh$ on the initial event
and a further $w$ on each event at $r=jw$. The law of the
displacement there dominates $p_n(z,r)\,dz$. Translation,
restriction to contacts in the horizon and division by $L$ give
the claim as for the spacing cost.
