# Risk of plain greedy splitting for the linear density

**Status.** Research draft, paper arguments only. Section 2 gives a stand-alone rate proof. Sections 3–7 give a proposed proof of a sharper, phase-dependent asymptotic formula. The entrance from large scales in section 6 particularly needs independent checking. Section 8 is numerical. The question whether the leading coefficient is exactly constant remains open.

## 1. Statement and normalization

Take $f(x)=1/2+x$ on $[0,1]$. Start with one bin. In each bin maximize the reduction in integrated squared error **against the true density**, stopping if the best reduction is zero. Use arbitrary cuts, admitting both limiting allocations of an observation at a cut. Ties may be broken measurably in either direction. This is the idealized greedy rule of [the first experiment](greedy-bins.md), not the spline pilot or the fixed fine grid. A strict improvement is the convention throughout.

Write $T=n^{1/3}$ and $L_n$ for squared loss. The rate is
$$
0<\liminf T^2 E L_n\le\limsup T^2 E L_n<\infty .
$$
The sharper proposed statement is that there is a continuous one-periodic $P$ such that
$$
T^2 E L_n = \int_0^1 f(x)^{2/3}
 P\big(\log_2 T-\tfrac13\log_2 f(x)\big)\,dx+o(1). \tag{1}
$$
A definition with no empirical samples is
$$
P(s)=\lim_{j\to\infty}\frac{E\,\mathcal G(W,[0,2^{j+s}])}{2^{j+s}},
$$
where $W$ is standard Brownian motion and $\mathcal G$ is the total cost after greedy splitting, with cost on a bin of length $l$ given by
$$
l^3/12+(\Delta W)^2/l .
$$
In particular replacing $n$ by $8n$ should leave the leading coefficient unchanged. A proof that $P$ is constant would establish the desired single constant. Conversely **any** nonzero nonconstant Fourier mode survives the integral in (1). The multiplier for frequency $k$ is
$$
\frac{(3/2)^{5/3-i\omega}-(1/2)^{5/3-i\omega}}{5/3-i\omega},
\qquad \omega=2\pi k/(3\log 2),
$$
which never vanishes. The phases of integer $n$ have every point as a subsequential limit.

Use coordinates $t=Tx$ and the process
$$
Z(t)=\big(N[0,t/T)-nF(t/T)\big)/T.
$$
Then **exactly** $nL_n$ is the sum of the above costs with $Z$ in place of $W$. On $[a,a+l]$ let $R(u)=Z(a+u)-Z(a)-u\Delta Z/l$. Orthogonal decomposition gives the gain
$$
D(u)=\frac{lu(l-u)}4-\frac{lR(u)^2}{u(l-u)},\qquad 0<u<l. \tag{2}
$$
At jumps use the specified one-sided values. A positive cut has $|R(u)|<u(l-u)/2$. Hence the change of the noise slope $\Delta Z/l$ on going to either child is at most **half the sibling length**. Along a nested line of descent the total change is at most half the length lost. The empirical recursion terminates for distinct observations. Only a cut creating an empty child can preserve the count along a branch. With the count fixed, the best such cut on either side either puts the boundary at the extreme observation or leaves the remaining width $w$ satisfying $w^2=m$ in original units, where $m$ is the empirical mass. This follows by maximizing $wm t-m^2t/[w(1-t)]$ for an empty left child. An empty right child cannot improve. After either event no further empty cut is profitable before the count drops.

## 2. The rate without a limit theorem

For any fixed window of length $b\ge1$ in $t$ coordinates, the oscillation of $Z$ has second moment at most $Cb$. In fact for every fixed $p\ge2$,
$$
E\operatorname{osc}(Z)^p\le C_p(b^{p/2}+b/T^{p-2}). \tag{3}
$$
This also holds for $b<1$. Symmetrize the centered counts on prefixes of the window, order observations and use the maximal inequality for independent signs conditional on their number. The binomial count has mean at most $1.5T^2b$, giving (3). Brownian motion with bounded variance rate satisfies the same estimate with the first term alone.

For analysis only, stop when length is below 1. On longer bins also stop if the best split fails to improve or falls outside the middle half. Call the latter cases bad. Descendants discarded this way can only decrease the cost. Put $O=\operatorname{osc}_I Z$ on a current bin of length $l$.

* On a retained split the **increase in noise energy** is at most $4O^2/l$. Indeed the midpoint maximizes the first term of (2), so the noise penalty at the chosen cut is no larger than at the midpoint.
* On a bad bin $l^3\le C O^2/l$, since the gain at the midpoint is at least $l^3/16-4O^2/l$ while any outer-quarter cut gains at most $3l^3/64$. So the entire remaining bias can be charged to the same bound.
* Short terminal bins contribute at most $T/12$ in bias. The initial noise energy is zero.

At scale $b\le l<2b$, $b=1,2,4,\ldots$, any point is covered by a bounded number of retained or bad nodes. They are nested there and each retained child has length at most $3/4$ of its parent's. Group nodes by the deterministic $b$-cell containing their left end. Each group lies inside a window of length $3b$ and has bounded size by integration of the overlap bound. Its expected charge is $O(1)$ by (3), even though the actual nodes depend on the sample. Summing $O(T/b)$ over dyadic $b$ gives $E(nL_n)=O(T)$. The lower bound follows from the sharp oracle theorem for $f$. Thus the order holds without a logarithmic factor. This argument alone gives no numerical value near 0.28.

For later use choose an independent uniform point in the original interval and follow its bin. The output at the point is the density of cost **averaged on its final bin**,
$$
Y=l^2/12+(\Delta Z/l)^2.
$$
Its expectation equals $T^2 E L_n$. For an infinite Brownian tree take the limit along the branch, which exists by the slope bound after (2). At finite depth this averaging gives exactly expected total cost per length. Dominated convergence on each fixed root follows from the slope bound.

These outputs are uniformly integrable on expanding roots. At each dyadic $b\ge1$ the probability of any bad bin of length in $[b,2b)$ containing the point is $O_p(b^{-3p/2})$ by (3) on a window of radius $2b$ about the point, since badness requires oscillation at least $c b^2$. Here $O_p$ means a constant depending on the moment order. Stop the branch at its first bad bin or first length below 1. In the latter case the length is at least $1/4$ by balance. In the former case at scale $b$ the final output is bounded by $C(b^2+\operatorname{osc}^2/b^2)$ on the same window by (2). Hölder's inequality with high moments gives even a bounded second moment. These statements also apply to a Brownian root of length tending to infinity with variance rate bounded above and away from zero.

## 3. Continuity on a fixed Brownian interval

We need more than a CLT for a single cut. Its endpoints in later generations are selected by the same path. Here are details justifying the continuity used below.

**Sharp contacts.** Almost surely, at every point $x$ where Brownian motion lies locally above a cone $W(x)-K|y-x|$, it is a strict local minimum with
$$
(W(y)-W(x))/|y-x|\longrightarrow+\infty.
$$
The analogous assertion holds for maxima. To see this, localize to a compact interval, integer $K$, and a fixed positive radius for the cone. Failure allows, after increasing $K$, another point $y$ at distance in $[h,2h]$ with $|W(y)-W(x)|\le 2Kh$ for arbitrarily small dyadic $h$. Cover the two points by mesh cells of width $h/8$. There are $O(1/h)$ possible pairs. Their minima differ by at most $C_Kh$, an event of probability $O_K(\sqrt h)$ by the independent Gaussian increment in the intervening gap. Conditional on the path increments in the two cells and gap, the two independent outside pieces must each stay above a descending line for a fixed distance, starting with slack at most the local oscillation plus $C_K h$. By reflection with drift, survival probability from slack $s$ is at most $C s$. Thus the probability for one pair is $O(h\,h^{1/4})$ by Cauchy–Schwarz and the fourth moment of local oscillation. The sum over pairs and dyadic scales converges. Two-sided Brownian motion is used so there is room on both sides. The resulting extrema are countable, since each is the unique extremum on some rational interval.

Suppose both endpoints are such extrema or fixed locations independent of the path. Almost surely, simultaneously for all such pairs (and any countable collection of fixed locations), the following hold.

1. A strictly positive maximizing split is unique and at a sharp extremum.
2. If no cut improves, the gain is strictly negative at every interior point.

For a nonzero residual at a maximizer or interior zero-gain contact in the second case, (2) supplies a smooth one-sided support near the contact, so the cone result applies. For a maximizing split with zero residual the midpoint is excluded by a continuous conditional law. Off the midpoint, toward the midpoint, maximality forces $|R(u+h)|\ge c\sqrt{|h|}$ for all sufficiently small steps in that direction. This cannot happen. Localize the endpoints in disjoint rational neighbourhoods away from a rational window around the cut, condition on the exterior and use the Brownian bridge law inside. On compact subwindows it is absolutely continuous relative to Brownian motion, also after subtracting the now fixed chord. A zero with such a one-sided gap would be a first hit of zero looking back from a rational point on that side. Before a first hit, the ratio of the absolute value to the square root of remaining time has liminf zero. Indeed the passage times between levels $2^{-j}$ and $2^{-j-1}$, divided by $2^{-2j}$, are independent with a common unbounded law by the strong Markov property. Use reflection for negative levels and time reversal on the window if necessary.

Finally two distinct positive maxima cannot tie, and an interior extremum cannot have gain exactly zero. Localize one extremum in its own rational interval of uniqueness disjoint from the endpoints and any competing extremum. A smooth vertical shift constant on that interval and supported away from the others preserves the designated extrema, and the gain equality is a nonconstant quadratic in the shift. Fubini and Cameron–Martin equivalence give probability zero. Use a countable union of choices of isolating intervals. For all the local arguments one may first restrict to a deterministic compact interval and subtract its left endpoint value, obtaining ordinary Brownian motion on that interval by stationary independent increments. When working with two-sided Brownian motion pinned at zero, subtract the value of the shift at zero from the whole shift, which leaves all chord residuals unchanged. The same conditioning argument above can use increments relative to a window endpoint, avoiding any issue with the pin.

**No infinite branch of positive limiting length for Brownian input.** Suppose lengths tend to $l_*>0$ and there are infinitely many cuts removing small left pieces. Slopes of all the nested chords are bounded by (2). At one such late cut use (2) with $u=h<l/8$. For $h<y\le l/4$, maximality implies
$$
R(y)^2\ge y(l-y)\left[\frac{R(h)^2}{h(l-h)}+\frac{(y-h)(l-y-h)}4\right]. \tag{4}
$$
In particular $|R(y)|\ge |R(h)|+c l(y-h)$ with an absolute $c>0$. Square the proposed bound, use $|R(h)|\le hl/2$, $y(l-y)\ge h(l-h)$ and take $c=1/32$. The large child's chord from $h$ to $l$ therefore has residual of magnitude at least $c l(y-h)$ there. The sign is constant. Up to the next left removal, right removals change this slope by at most $(l-l_*)/2$, which tends to zero. Consequently **before each sufficiently late left removal**, measured anew from its current left end, the residual has fixed sign and magnitude at least $c' u$ throughout a fixed right neighbourhood. The sign is the same from one removal to the next, by (4) and continuity at the cut. Flip the path if necessary to make it positive.

For such a removal at $h$, (4) also holds for $0<y<h$, directly by maximality. The derivative in $y$ of its right side has absolute value $O(h)$ on $[0,h]$, since $R(h)=O(h)$ and lengths are bounded above and away from zero. Hence
$$
R(y)\ge R(h)-C(h-y),\quad 0\le y\le h,
$$
by subtracting squares and dividing by $R(h)+R(y)\ge c'h$. Thus on **each** discarded piece the path lies above a descending cone based at its right endpoint, with a common constant since chord slopes are bounded. Values at successive left endpoints differ by at most a constant times their distance by $|R(h)|\le hl/2$. Telescoping to the limiting left endpoint $A$ gives the lower cone there on the left. The right cone follows by taking limits in the fixed right neighbourhood above. Yet the accumulating endpoints have values within $O(|x-A|)$ of the limiting value, contrary to sharp contacts. Reflection covers right removals.

**Consequence for local convergence.** Under locally uniform convergence of inputs to Brownian motion, allowing vanishing jumps with both one-sided values, and convergence of endpoints to two of the indicated extrema, any fixed number of strictly improving cuts on a branch converges by uniqueness and (2). Positive maxima stay away from the endpoints by the gain bound. A marked point independent of the Brownian path, or the origin in two-sided Brownian coordinates, is almost surely not an extremum. It thus chooses the same side eventually.

If the limiting branch shrinks to zero length, (2) makes subsequent changes in slope negligible. If it stops at positive length, both endpoints are sharp extrema and every compact interior subinterval has a strict negative gain margin. For precision, take small disjoint collars about both endpoints. As long as total endpoint displacements are sufficiently small, no improving cut is possible outside the collars by uniform convergence. In the collars take the child containing the marked point. The total change in the path value of either moving endpoint is bounded by a fixed constant times its displacement from its initial location: chord slopes are bounded and each step has $|R(h)|\le hl/2$ in terms of the discarded length $h$. Sharpness at each limiting endpoint therefore rules out moving into any closed annulus of positive inner radius inside its sufficiently small collar. Choose this inner radius smaller than the displacement allowance for the negative margin. Induction keeps both endpoints there for all remaining cuts. This proves convergence of the final averaged cost at the mark.

## 4. The large ancestor estimates

Here and below the natural length coordinate is still $t=Tx$, so the local limiting Brownian variance rate is $f(x)$. In the Brownian comparison experiment use a root of length $T$ with any constant variance rate in $[1/2,3/2]$. Center coordinates at the uniform mark $TU$. Write $T=2^{m+s}$, $0\le s<1$. At index $k\le m$ let $I_k$ be the **nominal** dyadic interval of length $L=2^{k+s}$ containing the mark. Going from $k$ to $k-1$ uses the next binary digit selecting the half. Track the actual greedy branch containing the mark. The following estimates compare its endpoints with the nominal ones at large $k$.

Let $e_k$ be the maximum endpoint position error multiplied by $L$. This scaling matters: errors of order one in position would already dwarf the random displacement of a large parent split. Write $z=L(x-c_k)$ for a candidate cut position $x$, where $c_k$ is the nominal midpoint. Take $M_k\ge1$ bounding both

* oscillation on the nominal interval enlarged by $L$ on each side, divided by $\sqrt L$,
* $\sqrt L\,|Z(c_k+z/L)-Z(c_k)|/(1+|z|)$ on the same window.

Intersect windows with the root. All fixed moments of $M_k$ are bounded uniformly by (3) conditional on the mark. For the second bound take dyadic radii $2^j/L$ starting at $1/L$, use $L\le T$ in (3), and sum a geometric series.

If $e_k\le L^2/10$ and $M_k\le cL^{3/2}$ for small enough $c$, the actual midpoint gives a positive gain and every best cut lies in the middle half. Put $d$ equal to its distance from the actual midpoint multiplied by $L$. The drop in the bias gain is $l(d/L)^2/4$ for actual length $l\asymp L$. The noise penalty coefficient $l/[u(l-u)]$ is least at the midpoint. Thus the drop is at most $4/l$ times the difference of the squared midpoint and chosen residuals. Their magnitudes are $O(M_k\sqrt L)$ and their difference is at most
$$
C M_k(1+e_k+d)/\sqrt L
$$
by the second bound and the change in chord value. These estimates include any one-sided values. Consequently $d^2\le C M_k^2(1+e_k+d)$, and on choosing the same half,
$$
e_{k-1}\le (e_k+d)/2\le (3/4)e_k+C M_k^2. \tag{5}
$$

Start with $e_m=0$. The geometric envelope $B_k=C\sum_{j>k} (3/4)^{j-k-1}M_j^2$ (up to $m$) has all fixed moments uniformly bounded. Except on an event tending to zero as $K\to\infty$, uniformly for $m\ge K$, every step $k\ge K$ satisfies the conditions and follows the nominal half. Indeed require $B_k,M_k^2\le L^{1/2}$ and the mark farther than $C' L^{-1/2}$ from the nominal midpoint. The excluded probabilities are summable over $k$ by the moment bounds and uniform relative position. Induct using (5). In particular actual errors at large indices are tight in these scaled units on the successful tail. No conditional independence of selected child paths was used.

## 5. Taking subsequences

Take a sequence $T\to\infty$ with phase $s\to s_0$ (endpoints 0 and 1 identified by reindexing). At the marked origin the following joint local limits hold:

* the nominal grid is a nested dyadic grid with lengths $2^{k+s_0}$, uniform offset at each level and independent fair choices of the enclosing halves going up;
* conditional on the macroscopic location $U$, the centered process relative to its value at the mark is a two-sided Brownian motion of variance rate $v=f(U)$, independent of that grid. Use the fixed rate $v$ in the Brownian comparison.

For the first claim, on each fixed largest cell the location is uniform, and its relative position becomes independent of the macroscopic location by Riemann sums. For the second, on a fixed window conditional on $U=u$ away from the boundary, the number of observations is binomial with mean of order $T^2$. Given the count, locations have the restricted density. The binomial CLT and the uniform empirical bridge theorem after the conditional CDF transform give Brownian motion on that window (bridge plus independent normal endpoint), since the conditional CDF tends uniformly to linear. The argument works along every $u_T\to u\in(0,1)$, giving the joint claim. Equivalently one can use disjoint count increments and (3).

Extract joint subsequences of the grid, process, branch endpoints at each fixed nonnegative index and final output. One may compactify endpoint coordinates and use a cemetery state after stopping. Keep also the least successful-tail index from section 4 (allow $m+1$ if needed), tight by that section. Use almost sure representation on these countable products, with local Skorokhod convergence to the continuous path giving uniform convergence on compacts. For all sufficiently large indices the limiting intervals are genuine, enclose the origin, obey the nominal half choices, and have scaled errors tight as $k\to\infty$. Their cuts maximize (2) with positive gain by midpoint comparison; one can enlarge the tail index so the comparison has strict slack. The estimates $e_k\le L^{1/2}$ and $M_k^2\le L^{1/2}$ hold eventually, with harmless changes of absolute constants.

Almost surely these limiting cuts are sharp extrema for all sufficiently large $k$. Indeed the normalized nominal midpoint residual $G_k=R_{I_k}(L/2)/\sqrt L$ has law $N(0,v/4)$. Its magnitude exceeds $L^{-1/4}$ eventually by a summable small-ball bound. The displacement errors $O(L^{-1/2})$ in position change this normalized residual by $o(L^{-1/4})$ almost surely. For example bound oscillations on deterministic, grid-relative windows of radius $C L^{-1/2}$ about the nominal endpoints and midpoint by $L^{1/8}$ eventually, by Brownian scaling and summability. The chord fraction changes by $O(L^{-3/2})$. Hence the cut residual is nonzero and the cone argument applies. Both endpoints at each sufficiently large level are cuts from higher levels, since the nominal half choices switch infinitely often. Thus section 3 determines the final output from any sufficiently high interval, with the stated continuity. What remains is uniqueness of this entrance from large scales.

## 6. Coupling the entrance from infinity

This is the delicate part of the proposed proof. The aim is uniqueness of the **tail** of the branch, not uniqueness of an optimizer under arbitrary changes in the endpoint data. Couple two subsequential laws conditionally on the same nominal grid, Brownian path $Z$, variance $v$ and mark data by regular conditional probabilities. Each has the eventual properties of section 5. We show that they agree at arbitrarily large indices almost surely. A single agreement above both tail thresholds suffices for the output, by section 3.

**Magnify the cuts.** For $L=2^{k+s_0}$ let $A_k,B_k'$ be the signed errors of the actual left and right endpoints relative to their nominal locations, multiplied by $L$. Write $D_k=(A_k+B_k')/2$ and $Q_k$ for the similarly scaled cut offset from $c_k$. Define
$$
V_k(z)=\sqrt L\{Z(c_k+z/L)-Z(c_k)\}.
$$
Conditional on the independent grid, each $V_k$ is a two-sided Brownian motion of rate $v$. On shifting indices by $k_0\to\infty$, any fixed finite collection of the environments
$$
(G_k,V_k,\text{half chosen at }k)
$$
converges jointly, conditional on $v$, to independent triples, with independent components $N(0,v/4)$, rate-$v$ two-sided Brownian motion, and a fair bit. Indeed the $G$'s are orthogonal Haar increments on nested intervals. Microscopic windows on fixed compact $z$-sets are eventually disjoint for any fixed distinct relative indices. Cross covariances between a microscopic increment and any of the finitely many normalized Haar increments are $O(1/L_{k_0})$ since lengths are comparable. These bounds are uniform in the grid and marginal path tightness is automatic.

Extract a joint shifted limit on indices $i\in\mathbb Z$, including both chains' scaled errors, cuts and indicators of **exact equality of both endpoints** at each index. Use arbitrary finite placeholders outside the successful tails, since failure at any fixed shifted index has probability tending to zero. Tightness follows from (5), and the limiting errors have uniformly bounded first moments by the geometric envelope (truncate before passing to the limit). In this paragraph and below generic indices refer to the shifted array.

In the shifted limit every chosen $Q_i$ minimizes over $z\in\mathbb R$
$$
(z-D_i)^2/4+8G_i V_i(z). \tag{6}
$$
Indeed subtract the cost of cutting at the nominal midpoint and multiply the difference by $L$. The bias term becomes $(l/L)((z-D_k)^2-D_k^2)/4$. For the noise term the residual at the nominal midpoint divided by $\sqrt L$ is $G_k+o_P(1)$; changing the cut by $z/L$ changes the residual by $V_k(z)/\sqrt L+O_P(L^{-3/2})$ on compact sets. The coefficient $l/[u(l-u)]$ differs from $4/l$ by $O_P(L^{-5})$. These expansions hold uniformly for bounded scaled endpoint errors. Local convergence of the objectives and tightness of the cuts prove (6). The next pair of errors at $i-1$ consists of the retained error and $Q_i$, each divided by two, in the order given by the bit.

We need one detail stronger than convergence of values. On every fixed compact window, before passage to the limit the rescaled objective is a smooth function of **two** variables $(z,w)$ evaluated at $w=V_k(z)$. After dropping a constant, its first partial derivatives converge on bounded rectangles to those of (6) with $V_i(z)$ replaced by $w$. This follows from the same expansion treating $w$ as an independent variable. For instance the bridge changes by $w/\sqrt L-z\Delta Z/(Ll)$, and $l/L\to1$. The required ancillary convergences can be included in the joint almost sure representation, with errors tending to zero in probability before extraction.

**An envelope using only higher indices.** Write $e_i=\max(|A_i|,|B_i'|)$ and $H_i=1+\sup_z |V_i(z)|/(1+|z|)$. Comparing (6) to $z=D_i$ gives
$$
|Q_i-D_i|^2\le C|G_i|H_i(1+e_i+|Q_i-D_i|).
$$
Absorbing a small multiple of $e_i$ after taking square roots yields
$$
e_{i-1}\le \tfrac34 e_i+J_i,\qquad
J_i=C(1+|G_i|H_i).
$$
$J_i$ has finite mean by Brownian maximal inequalities. Iteration and the uniform moment bound give, simultaneously for both chains,
$$
e_i\le S_i=\sum_{j>i}(3/4)^{j-i-1}J_j \quad\text{a.s.}
$$
The remainder vanishes in $L^1$. In particular $S_i$ depends only on higher indices, even though the actual input errors may depend on the whole environment.

**Forcing one common cut.** For any fixed integer $M$ we describe an event of positive probability in one triple, independent of the bit, working simultaneously for every $|D|\le M$. Require $1<G<2$. Pick a fixed integer $K$ much larger than $M+2$. Require a minimum at $p\in(-1,1)$ of $V$ on $[-K,K]$ with
$$
V(z)-V(p)\ge a|z-p|\qquad (|z|\le K),
$$
where $a$ is large compared with $K+M$. Outside this window require $V(z)\ge V(p)-z^2/200$. Then (6) has unique global minimum $p$ for every such $D$. For $|z|>K$ use $(|z|-M)^2/4-(M+1)^2/4>16 z^2/200$.

Here are probability details. On $[-1,1]$ the Brownian minimum is a.s. interior and sharp, so the minimum chord slope away from it is strictly positive by compactness. Shrinking the initial window to $[-b,b]$ increases the slope in law by $b^{-1/2}$. Thus the cone with slope $2a$ has positive probability on a sufficiently small window. Conditional on that window, both extensions can stay above the shallower cone up to $K$ and end arbitrarily high, with positive probability by full support of Brownian increments. From sufficiently high endpoints both tails stay above the indicated downward parabolas with positive probability, by subquadratic growth. These arguments hold for each allowed $v$.

**Transferring exact equality.** Include the indicator of the compact cone condition on $[-K,K]$ (and its minimizing position) in the shifted convergence for every integer choice of $M,K,a$. This is legitimate without a continuity assertion about that condition: its joint marginal with $V_k$ is exactly fixed given $v$ and remains the same in the limit. One can use a countable product of indicators and positions. On the forcing event with both incoming errors bounded by $M$, both limiting cuts equal $p$. Thus both prelimit cuts in the almost sure representation are eventually inside $[-K,K]$. The prelimit microscopic path has the compact cone at its own minimum $p_k$. On a rectangle containing its range the objective's $w$-derivative is eventually greater than 4, and its absolute $z$-derivative is at most $K+M+2$ by the derivative convergence above. Choose $4a>K+M+2$. The mean value inequality now forces both prelimit cuts to equal **exactly** $p_k$. This step concerns the two coupled Brownian entrances from section 5, not two empirical paths.

**Two cuts erase both errors.** With positive probability $S_i\le M$ for a sufficiently large integer $M$. Force the event at $i$ and $i-1$, with opposite half choices. In the shifted limit the second incoming errors are bounded by $\max(M,1)/2$. By the exact equality argument both prelimit cuts agree at each of these indices, and the second half choice drops the previously retained outer endpoint. Thus the limiting equality indicator at $i-2$ is one. Conditional on $v$ the sufficient events are shifts of a positive-probability event of an iid sequence (the envelope uses only indices above $i$). By ergodicity they occur almost surely somewhere, indeed infinitely often. If necessary take a countable union over $M$.

For clarity, if the two original entrances had positive probability of disagreement at all sufficiently large indices, there would be a deterministic threshold beyond which all indicators were zero with probability $p>0$. Every finite shifted window would inherit probability at least $p$ of all zeros, hence so would the entire two-sided limiting array by decreasing intersections. This contradicts the forcing argument. The two entrances must therefore agree arbitrarily high, as claimed.

## 7. Identification

For every fixed phase and variance the Brownian comparison roots supply at least one entrance by compactness. The coupling proves that all subsequential outputs are identical in law for a common environment distribution. This also compares the empirical limit to the experiment that first draws $U$, then uses a Brownian root of rate $f(U)$ and an independent uniform relative mark. The latter has the same limiting joint environment; no conditioning of the empirical sample on the ancestral cuts is needed. Uniform integrability from section 2 transfers the conclusion to means.

For unit variance this gives the limit defining $P$ for **every** sequence of growing root lengths whose phases tend to $s_0$. This implies continuity by diagonal selection and period one by shifting indices. Brownian scaling $t=v^{1/3}y$ multiplies each bin cost by $v$ and hence the cost per length by $v^{2/3}$. Conditioning in the comparison experiment and using the uniform moment bounds gives (1) along each convergent phase subsequence, and therefore along the full sequence. This proof, if confirmed, also applies directly to the Brownian model without appeal to any empirical approximation.

### Fitting the slope from the same sample

There is a genuinely data-based case. Fit the line
$$
g(x)=1+\hat b(x-1/2),\qquad
\hat b=\operatorname{clip}_{[1/4,7/4]}\big(12(\bar X-1/2)\big)
$$
and greedily minimize against $g$ without any grid restriction. Under the stated linear density the unclipped estimator is unbiased and $K=\sqrt n\,|\hat b-1|$ has bounded moments of every fixed order by Hoeffding. For the pilot loss, divide $n\|H-g\|_2^2$ by $\hat b^2$. The cost has **exactly** the original form with
$$
\widetilde Z(t)=\hat b^{-1}\left[Z(t)+T^2(F(t/T)-F_g(t/T))\right].
$$
The added drift has oscillation at most $Kb/(2\sqrt T)$ on any length $b\le T$, hence obeys (3) and tends to zero in increments on fixed windows. The estimates conditioning only on the independent mark are unchanged. Since $\hat b\to1$, the same local limit holds. The empty-child calculation just replaces the terminal squared width $m$ by $m/\hat b$. Thus the rate argument applies directly, and the phase argument has the same limiting environment. Uniform integrability permits restoring the factor $\hat b^2$. Finally $T^2 E\|f-g\|_2^2=O(T^2/n)=o(1)$, so Cauchy–Schwarz transfers both conclusions to true loss. This does not justify replacing the fit by an arbitrary nonparametric pilot.

For implementation in a bin of original width $w$, empirical mass $m>0$, and fraction $z$ of its observations on the left, maximize
$$
\hat b wm(t-z)-(m^2/w)(t-z)^2/[t(1-t)]
$$
over the allowed relative positions $t$ in that observation gap. Thus the sole change to the cut calculation in [affine.cpp](../sim/greedy/affine.cpp) is to use $h=\hat b w^2/m$. The width-based stopping heuristic is off for the theorem.

### A single constant if the initial scale is randomized

One consequence of (1), even if $P$ varies, is a logarithmic average for the **original** procedure. Put $a_n=n^{2/3}E L_n/\int f^{2/3}$. Then
$$
\lim_{N\to\infty}\frac1{\log 8}\sum_{n=N}^{8N-1}\frac{a_n}{n}
=\bar P:=\int_0^1P(s)\,ds
$$
by Riemann sums. There is also a modified procedure at a single $n$. Independently draw $V$ uniformly on $[0,1]$, start with $J=\lceil T^{1/2}2^V\rceil$ equal bins and run plain greedy inside each. Its proposed limiting normalized risk is $\bar P$. Indeed for deterministic $J\to\infty$ with $T/J\to\infty$, start the marked branch at its equal-bin root of length $T/J$. Its relative position is uniform, the nominal grid limit in section 5 is unchanged except for phase $\log_2(T/J)$, and (3) and the slope bound still give uniform integrability. The initial slope need not vanish, but its second moment is $O(J/T)$ by (3). Thus the same subsequence argument applies. The error tends to zero uniformly over the displayed range of $J$ by deterministic sequence selection. Average over $V$, using $\log_2(T/J)=\tfrac12\log_2 T-V+o(1)$ uniformly. This is an alternative way to eliminate a possible phase, not a proof of constancy for the one-bin start.

## 8. Numerical estimate, not a bound

[Code](../sim/greedy/phase.cpp) and [results](../sim/greedy/brownian.csv). At base length $B$ use the first $B2^{j/8}$ units of the same Brownian path, rounded to the nearest mesh point, $0\le j\le8$. Divide cost by actual length. Average the first eight phases within each replicate, reserving the last for a check one octave up. The meshes are nested, so the differences are much better measured than individual risks. The solver searches outward from the midpoint and stops when the approximation cost alone rules out all remaining cuts. A separate implementation with no pruning agreed on 2,000 small random trees.

| Base length | Paths | 64 cells/unit | 256 | 1,024 | 4,096 |
|---:|---:|---:|---:|---:|---:|
|32|800|0.32299|0.30866|0.30227|0.29926|
|128|1,000|0.31715|0.30294|0.29654|0.29358|
|512|3,600|0.31564| | | |

At base 128 the last three changes are $-0.014208$, $-0.006406$ and $-0.002956$ (paired SE 0.000060, 0.000039, 0.000024). A rough extrapolation takes 0.31564 at base 512, subtracts the three observed improvements at base 128 and another 0.0025–0.0030 if successive improvements keep shrinking by factors 0.46–0.50. This yields **0.2891–0.2896** before any further length correction. A $1/B$ correction inferred from the 64-cell column would subtract about 0.0005 more. Neither extrapolation is justified by the proof. In particular, a mesh correction for the optimal histogram cannot automatically be used for the greedy tree. My working estimate is **about 0.29**, with no certified error bar. These experiments use a Brownian mesh, not a sample histogram with estimated target.

At base 512 with 64 cells per unit the eight means range from 0.31541 to 0.31603, with individual SE 0.00035–0.00046. No clear phase effect is visible. This is compatible with a small periodic effect or a constant. It does not settle the question. A useful independent check would be to couple much longer trees at fixed phase and use the paired changes across meshes as control variates.
