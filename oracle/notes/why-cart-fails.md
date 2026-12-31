# Why trees fail when they choose cuts from the data

*Part of [Why CART fails and greedy splitting works](cart.md), which has the results in short.*

*By an AI agent. Proofs on paper. Another agent refereed the theorem and found it correct, and the repairs that it asked for are made below. Part (a) of the theorem for $M$ random candidates is in Lean ([`cart_low`](../lean/RandomCuts/CartMain.lean), [`cart_mean`](../lean/RandomCuts/CartMain.lean)), and so is its analogue for samples ([entry](../entries/fitted-trees.md#1-all-cuts)). Part (b) for $M$ random candidates is in Lean too ([`greedy_bounded`](../lean/RandomCuts/CalmMain.lean)). Part (b) for all cuts is in Lean as well ([`all_cuts_bounded`](../lean/SmallClaims/AllCuts.lean)), with the same proof and $\beta=\frac14$. Part (a) for all cuts with a least length is on paper only. No human has checked this note. The proof of the theorem uses no earlier draft, except where the statement for samples says so.*

**In words.** Greedy splitting with known $f$ cuts where signal minus noise is largest. More possible cuts give it more places where the noise is *small*. A tree that sees only the data cuts where signal plus noise is largest *in size*. In a short bin there is little signal, so it cuts where the noise is largest, and more possible cuts give it more extreme noise. The largest of the noise over $M$ random cuts, squared, grows like $\log\log M$. Every pruning has to pay for it: either it keeps such a cut and pays the noise, or it removes the cut and keeps a long bin. So the loss tends to infinity with $M$, even if the pruning knows $f$ and the noise. Greedy splitting with known $f$ has a loss that is bounded for all $M$.

The theorem needs no limiting constant and no period in $\log l$. (a) holds for every $l\ge10(\log\log M)^{1/3}$ and (b) for every $l\ge1$, with constants that do not depend on $l$.

**What it does not explain.** The loss tends to infinity because cuts may come close to the ends of a bin. If cuts are allowed only at fractions in $[\eta,1-\eta]$, the largest $|Z|$ is finite and the best pruning has a bounded loss ([grow-and-prune.md](grow-and-prune.md), section 1). In simulations it still loses to equal bins: 0.89 to 0.92 for cuts in the middle half. For that, and for ordinary $M$, there is no proof.

## The theorem

**Model.** $S(x)=\frac{x^2}2+W(x)$ on $[0,l]$, as in [grow-and-prune.md](grow-and-prune.md). A cut of a bin of length $r$ at fraction $p$, $q=1-p$, changes the true cost by $Z^2-a$, with $\sqrt a=\frac12r^{3/2}\sqrt{pq}$ and $Z=R/\sqrt{r\,pq}$, where $R$ is $W$ minus its chord. The data show the gain $(\sqrt a-Z)^2$.

**Allowed cuts.** Either $M$ fresh uniform candidates in each bin, or all cuts that leave pieces of length at least $\delta$. In the second case put $M=1/\delta$.

* *Data tree:* cut at the largest $(\sqrt a-Z)^2$. Stop, prune, or both, in **any** way, also with knowledge of $f$ and $W$.
* *Greedy tree:* cut at the largest $a-Z^2$ and stop if it is not positive.

**Theorem.** There are absolute constants $c>0$, $C$ and $M_0$ such that for all $M\ge M_0$ and all $l\ge10(\log\log M)^{1/3}$:

(a) every rule of the first kind has
$$E[\text{cost}]\ \ge\ c\,(\log\log M)^{2/3}\,l .$$
This is true even if the pruning is the best one for the path. The bound also holds for the cost itself, with probability tending to one as $M\to\infty$.

(b) the greedy tree has $E[\text{cost}]\le C\,l$. This holds for all $M\ge2$ and $l\ge1$, and for all cuts without a least length.

So $C_M^{\rm prune}\to\infty$ as $M\to\infty$, where the constant exists by Theorem 2 of [grow-and-prune.md](grow-and-prune.md). In particular growing by the largest gain and pruning, however it is done, is in the end worse than equal bins of the best width (0.825) and than the taut string (0.664).

**Corollary (samples).** Let $f\in H^1[0,1]$, $m_n=n^{1/3}$, $J=\int(f|f'|)^{2/3}>0$. Start from equal bins of width between $\frac A{2m_n}$ and $\frac A{m_n}$, with $M$ candidates in each bin. For every $K$ there is $M_K$ such that for all $M\ge M_K$ there is $A_0(f,M,K)$ with $\liminf_n n^{2/3}E\,L\ge KJ$ for all $A\ge A_0$ and every pruning of the data tree. There is an absolute constant $C'$ such that for all $M\ge2$ there is $A_1(f,M)$ with $\limsup_nn^{2/3}E\,L\le C'J$ for the greedy tree and all $A\ge A_1$.

*Proof.* For the first part we use only that the cost of the best pruning in a starting bin converges in law, which is the first half of the proof of Theorem 7(b) of [grow-and-prune.md](grow-and-prune.md), a draft. Put $g=(f|f'|)^{2/3}$ and $\lambda=(f/f'^2)^{1/3}$. By Fatou's lemma and (a)
$$\liminf_n n^{2/3}E\,L\ \ge\ \int_{ff'\ne0}g\inf_{a\in[A/2,A]}V_M(a/\lambda)\,dx\ \ge\ c(\log\log M)^{2/3}\int g\,1\Bigl\{\frac A{2\lambda}\ge10(\log\log M)^{1/3}\Bigr\}dx ,$$
and the last integral tends to $J$ as $A\to\infty$. The second is Theorem B of [the note on samples](random-candidates-samples.md) with (b). $\square$

## A look at the selection

The first bins of length at most 2 (and at least $\frac14$) in trees on $[0,32]$, all cuts on a mesh. Mean of $Z^2$ at the cut chosen in them, standard errors at most 0.12. *Fresh* is a new path on a bin of the same length as in the data tree. The last column averages over the bins that greedy splitting does cut. [Code](../sim/cart/selection.cpp).

| mesh | data tree | fresh path | greedy, known $f$ |
|:--|--:|--:|--:|
| $1/16$ | 2.91 | 3.22 | 0.02 |
| $1/64$ | 4.19 | 4.24 | 0.01 |
| $1/256$ | 5.41 | 4.94 | 0.01 |
| $1/1024$ | 6.55 | 5.54 | 0.01 |
| $1/4096$ | 7.29 | 6.09 | 0.01 |
| $1/16384$ | 8.03 | 6.34 | 0.01 |

A cut at random has mean 1. On the coarsest mesh the bins of the data tree are a little calmer than fresh ones, and from $1/256$ on they are noisier. That is the point where the proof needs care. The table illustrates it and tests no step.

## Proof of (a)

Write $m=\sqrt{\log\log M}$, $\Lambda=\frac14m^{2/3}$, so $\Lambda^{3/2}=\frac m8$. $\log$ powers of $M$ are written $\mathrm{pl}$ (they may change from line to line). $\mathrm{osc}_I$ is the oscillation of $W$ on $I$. A cut is *balanced* if $pq>\frac1{40}$. Then both pieces have a share of at least $\frac1{40}$. Extend $W$ to the whole line, and let $x$ be uniform on $[0,l]$, independent of everything else.

**Step 1. What every pruning has to pay.** Follow the bins of the grown tree around $x$ downwards. Consider the first time that one of these things happens:

1. a bin of length in $(\Lambda,40\Lambda]$ gets a cut that is not balanced,
2. a bin in $(\Lambda,40\Lambda]$ gets a balanced cut, and the piece $I_1$ around $x$ has length at most $\Lambda$. Then $|I_1|\ge\Lambda/40$,
3. a bin longer than $40\Lambda$ is cut and the piece around $x$ has length at most $\Lambda$.

One of them happens, as the bins become arbitrarily short (or of order $\delta$). The *key cut* of $x$ is the cut in 1 or 3, and in case 2 the first cut of $I_1$. Call $x$ *good* if its key cut has $Z^2\ge c_0m^2$, $c_0=10^{-4}$.

Take any pruning and a good $x$. If the final bin around $x$ is longer than $\Lambda/40$, it has bias at least $\frac{\Lambda^2}{19200}$ per length. Otherwise all bins around $x$ that are longer than $\Lambda/40$ are cut, so the key cut is in the pruning (the bins of the key cuts are at least this long). It pays $Z^2\ge c_0m^2$. The points with the same key cut have total length at most $40\Lambda$: in case 1 they lie in the bin, in case 2 in $I_1$, in case 3 in the pieces that are at most $\Lambda$ long. The three cases have different ranges for the length of the bin of the key cut, so no cut is used in two cases. The cost is the sum of the biases, $\sum Z^2$ and the noise of the root. So
$$\text{cost}\ \ge\ \min\Bigl(\frac{\Lambda^2}{19200},\ \frac{c_0m^2}{40\Lambda}\Bigr)\cdot|\{x\text{ good}\}|\ \ge\ 2c\,m^{4/3}\,|\{x\text{ good}\}|,$$
for all prunings at once. It remains to show $\Pr(x\text{ not good})\to0$ as $M\to\infty$, uniformly in $l$. Then Markov's inequality gives the statement about the cost itself.

**Step 2. Cases 1 and 3.** Let $\mathcal O$ be the event that some interval $I\ni x$ with $|I|\ge\Lambda$ has $\mathrm{osc}_I>\frac1{50}|I|^2$. By the Gaussian tail for each dyadic length, $\Pr(\mathcal O)\le Ce^{-c\Lambda^3}\to0$. *This is about all intervals at once, so it does not matter how the bins were chosen.*

Let $I$ be a visited bin of length $r>\Lambda$, not $\mathcal O$, and let there be an allowed cut with $pq\ge\frac3{16}$. Its $\sqrt a$ is at least $0.216\,r^{3/2}$ and its $|Z|$ at most $2.31\,\mathrm{osc}_I/\sqrt r\le0.047\,r^{3/2}$. A cut that is not balanced has $\sqrt a\le0.080\,r^{3/2}$. If it is chosen it has
$$|Z|\ge(0.216-0.047-0.080)\,r^{3/2}\ge0.08\,\Lambda^{3/2}=0.01\,m .$$
So $x$ is good in cases 1 and 3.

With $M$ candidates there may be none with $pq\ge\frac3{16}$, with probability at most $2^{-M}$ at each bin, independent of $W$ and of the past. For case 1 the bin is one of the first $K_0=150$ visited bins with length in $(\Lambda,40\Lambda]$, since all earlier cuts there were balanced and each of them shortens the bin by a factor at most $\frac{39}{40}$. So this costs $150\cdot2^{-M}$. For case 3 the piece around $x$ has length at most $\Lambda$ with probability at most $2\Lambda/r$, given the bin and the cut. The mean number of visited bins with length in $[b,2b)$ is at most $CM$: with probability at least $\frac12$ all candidates have $\min(p,q)\ge\frac1{4M}$, and then $x$ is in the larger piece with probability at least $\frac12$, whichever cut is chosen, so that $\log r$ falls by between $\frac1{4M}$ and $\log2$. So the fall, truncated at 1, has mean at least $\frac1{16M}$ at each visit, and over the visits to $[b,2b)$ the truncated falls add up to at most $1+\log2$. The sum over dyadic $b\ge40\Lambda$ is at most $CM2^{-M}$.

**Step 3. Case 2, reduction to one point of the path.** Let $A$ be the bin with the balanced cut $\alpha$, and $I_1$ the piece around $x$. One end of $I_1$ is $\alpha$. Suppose that $x$ is not good. The chosen cut in $I_1$ has $|Z|<\sqrt{c_0}\,m$ and $\sqrt a\le\frac14\Lambda^{3/2}=\frac m{32}$. It has the largest $|\sqrt a-Z|$. So **every** allowed cut in $I_1$ has
$$|Z|\le2\cdot\tfrac m{32}+\tfrac m{100}<\tfrac m8 .\tag{1}$$
The path is calm near $\alpha$ at all scales. For a fixed point this is very unlikely, by the law of the iterated logarithm. But $\alpha$ was chosen using the path, and there are exceptional points where the path is calm. We use what the choice of $\alpha$ says about the path near $\alpha$.

*The choice of $\alpha$.* Let $T=\sqrt{r\,pq}\,(Z-\sqrt a)$ at the cuts of $A$, $r=|A|\le40\Lambda$, and let $\sigma$ be the sign of $T(\alpha)$. All allowed cuts $\beta$ of $A$ have $\sigma T(\beta)\le|T(\alpha)|\,\varphi(\beta)/\varphi(\alpha)$ with $\varphi=\sqrt{r\,pq}$. The cut is balanced, so $\varphi$ is Lipschitz near $\alpha$ relative to $\varphi(\alpha)$. Off $\mathcal O$ all slopes that occur are $\mathrm{pl}$. $T$ is $W$ plus a function with slope at most $\mathrm{pl}$. So with $\kappa=\log M$, for large $M$,
$$\sigma\bigl(W(\beta)-W(\alpha)\bigr)\le\kappa|\beta-\alpha|\quad\text{for all allowed cuts }\beta\text{ of }A\text{ with }|\beta-\alpha|\le h_1:=\kappa^{-2}.\tag{2}$$
So $\alpha$ is nearly a local maximum of $\sigma W$, **from both sides**.

*From cuts to all points.* Let $\eta=(\log M)^3/M$ and $y=(\log M)^3M^{-1/2}$. Up to probability $M^{-5}$, $|W(s)-W(t)|\le y$ for all $|s-t|\le2\eta$ within $100\Lambda$ of $x$. Fix a grid of cells of length $\eta$. With $M$ candidates, those of $A_k$, one of the first 150 visited bins in $(\Lambda,40\Lambda]$, are independent and uniform given $A_k$ and $W$. So every cell inside $A_k$ contains one, up to probability $C\frac\Lambda\eta e^{-c(\log M)^3/\Lambda}\le M^{-10}$. The same holds for $I_1$ given $I_1$ and $W$. If $\alpha$ is the only one in its cell, use that the increment over the cell is at most $y$. With all cuts this is trivial. (The cuts are at least $\delta=1/M\le\eta$ away from the ends.) So (1) and (2) give, for large $M$, with $h_0=M^{-1/2}$ and $\tau=\pm1$ the side of $I_1$,
$$\sigma\bigl(W(\alpha\pm h)-W(\alpha)\bigr)\le\kappa h+2y\quad(0\le h\le h_1),\tag{3}$$
$$\bigl|W(\alpha+\tau h)-W(\alpha)\bigr|\le\tfrac38m\sqrt h\quad(h_0\le h\le h_1).\tag{4}$$
We use (3) and (4) up to $2h_1$, which changes nothing in the proof. In (4) the slope of the chord of $I_1$ is at most $\mathrm{osc}_A/|I_1|\le\frac{r^2}{50}\cdot\frac{40}r\le32\Lambda\le\kappa$, since $|I_1|\ge\frac r{40}$. So it adds at most $\kappa h\le2\sqrt h$. Let $\mathcal G(\alpha)$ be the event (3) and (4) with some $\sigma,\tau$. It depends on $W$ near $\alpha$ only, and not on the bins.

**Step 4. Counting.** The bin $A$ is one of the first 150 visited bins in $(\Lambda,40\Lambda]$. Fix the index $k$ and let $A_k$ be this bin. It depends on $W$ and on earlier candidates.

*$M$ candidates.* The candidates of $A_k$ are independent of $W$ and $A_k$, and uniform. The probability that one of them satisfies $\mathcal G$ is, given $W$ and $A_k$, at most
$$\frac M{|A_k|}\int_{A_k}1_{\mathcal G(\alpha)}\,d\alpha\ \le\ \frac M\Lambda\int_{|\alpha-x|\le40\Lambda}1_{\mathcal G(\alpha)}\,d\alpha .\tag{5}$$
*The right side does not depend on the bin.* Its mean is $80M\Pr(\mathcal G(0))$.

*All cuts.* Divide $[x-40\Lambda,x+40\Lambda]$ into cells of length $\delta$. If $\alpha$ satisfies (3) and (4), the left end of its cell does with $4y$ for $2y$ and $\frac12$ for $\frac38$. So the probability is at most $80\Lambda M\Pr(\mathcal G'(0))$, with these constants in $\mathcal G'$.

So all that is needed is $\Pr(\mathcal G')\ll1/(M\Lambda)$. One nearly maximal side has probability about $M^{-1/2}$, two have $M^{-1}$. This is just as many as there are cuts, up to $\mathrm{pl}$. The calm (4) adds a factor that is smaller than every $1/\mathrm{pl}$:

**Lemma.** $\Pr(\mathcal G'(0))\le\dfrac{\mathrm{pl}}M\,\exp\bigl(-c(\log M)^{1/2}\bigr)$.

*Proof.* The two sides are independent. Let $X(h)=4y+\kappa h-\sigma W(\pm h)$, a Brownian motion with drift $\kappa$ from $4y$. (3) says that it stays positive up to $h_1$. By Girsanov's formula and since Brownian motion killed at zero is the Bessel process of dimension 3 after a change of measure, for every event $\mathcal E$ of the path up to $h_1$
$$\Pr(X>0\text{ on }[0,h_1],\mathcal E)\le E^{(3)}\Bigl[\frac{4y}{X(h_1)}e^{\kappa X(h_1)};\mathcal E\Bigr]\le\frac{Cy}{\sqrt{h_1}}P^{(3)}(\mathcal E)^{1/2}.$$
Here $\kappa\sqrt{h_1}=1$, and $E^{(3)}[(X/\sqrt{h_1})^{-2}e^{2X/\sqrt{h_1}}]\le C$ by Hölder's inequality, since $E|v+N|^{-5/2}\le E|N|^{-5/2}<\infty$ for a normal vector $N$ in $\mathbb R^3$. The side opposite to $I_1$ gives $Cy/\sqrt{h_1}$.

On the side of $I_1$, (4) and $y\ll\sqrt{h_0}$ give $X(h)\le\frac23m\sqrt h$ on $[h_0,h_1]$, for large $M$. The Bessel process is the length of a Brownian motion $B$ in $\mathbb R^3$. At $s_i=4^ih_0$ we have $|B(s_{i+1})|\le\frac43m\sqrt{s_i}$. Given $B(s_i)$, the probability of this is largest for $B(s_i)=0$ (Anderson's inequality), so at most $\Pr(|N_1|\le\frac{4m}{3\sqrt3})$ for one normal coordinate $N_1$. As $(\frac4{3\sqrt3})^2/2<0.3$, this is at most $1-e^{-0.4m^2}=1-(\log M)^{-0.4}$ for large $m$. There are at least $c\log M$ steps. So $P^{(3)}\le\exp(-c(\log M)^{0.6})$. The product of the two sides is at most $C\frac{y^2}{h_1}\exp(-\frac c2(\log M)^{0.6})$, and $\frac{y^2}{h_1}=\frac{(\log M)^8}M$. $\square$

So the probability that $x$ is in case 2 and not good is at most $150\cdot\mathrm{pl}\cdot e^{-c(\log M)^{1/2}}+\Pr(\mathcal O)+o(1)\to0$. This proves (a). $\square$

*What the Lean proof does differently.* It uses cells of length $M^{-1/2}$, so that $\log\log$ changes by a constant only and every short bin has a candidate in every cell with overwhelming probability. Then all cells near $x$ can be tried at once, and (5) is not needed.
It never uses that the candidates miss the exceptional points. In a bin longer than $100\Lambda$ a cut counts as balanced if it is more than $\Lambda$ away from both ends. So a long bin never leaves a piece shorter than $\Lambda$ by a balanced cut, and case 3 disappears.

## Proof of (b)

Let $j$ be the allowed cut nearest the middle, with $\beta=pq$ there. It has the largest $a$. If $V=Z^2$ and $B=a$ at the cuts, the choice of greedy splitting at $\hat\jmath$ gives $B(\hat\jmath)-V(\hat\jmath)\ge B(j)-V(j)$, and so
$$V(\hat\jmath)\le V(j)\le\frac{\mathrm{osc}_I^2}{r\beta},\qquad B(\hat\jmath)\ge B(j)-V(j),$$
and if it stops, $B(j)\le V(j)$. **Only the noise at one cut matters, and the place of this cut was not chosen by looking at $W$.**

With all cuts the tree may be infinite. Its cost is then the limit over the depth, which exists since each cut lowers the cost. A best cut exists whenever a cut helps, since $\limsup(a-Z^2)\le0$ at the ends. Going on lowers the cost, so for a bound we may stop earlier. Stop at bins with $r<1$, with bias at most $\frac{r}{12}$. For $r\ge1$ and $\Pr(\beta\le t)\le(4t)^M\le(4t)^2$ when $4t\le1$:

* *It stops.* Then $\frac{r^3\beta}4\le\frac{\mathrm{osc}^2}{r\beta}$, so $\beta\le2\,\mathrm{osc}/r^2$. This has probability at most $64\,\mathrm{osc}^2/r^4$ given $W$ and the past, and costs $\frac{r^3}{12}$. The mean is at most $C\,\mathrm{osc}^2/r$.
* *$\beta\ge\frac3{16}$ and $B(\hat\jmath)<\frac12B(j)$.* Then $B(j)\le2V(j)$ and the whole bias is at most $CV(j)\le C\,\mathrm{osc}^2/r$. Stop here.
* *$\beta\ge\frac3{16}$ and $B(\hat\jmath)\ge\frac12B(j)$.* The noise rises by at most $C\,\mathrm{osc}^2/r$, and both pieces are at most $(1-c)r$ long.
* *$\beta<\frac3{16}$ and it cuts.* The noise rises by at most $\mathrm{osc}^2/(r\beta)$, and $E[1/\beta]\le C$ for all $M\ge2$.

Given $W$ and the past $\beta\ge\frac3{16}$ has probability at least $\frac12$. So for each point $x$ and each $b=2^i$, the number of visited bins with length in $[b,2b)$ has mean at most a constant, *given $W$*. In each of them the oscillation is at most that over $[x-2b,x+2b]$, whose square has mean at most $Cb$. The charge per length in one visited bin is at most $C\,\mathrm{osc}^2/b^2$. So the expected cost per length is at most
$$\frac1l+\frac1{12}+C\sum_{b=2^i\ge\frac12}\frac{b}{b^2}\le C'.$$
For all cuts $\beta=\frac14$ always. $\square$

*What the Lean proof does differently.* It does not count visited bins. For a fixed path it bounds the mean cost after $d$ rounds by induction on $d$, for all bins $I=(a,c)$ of length $r$ at once, by
$$\frac{(W(c)-W(a))^2}r+\frac r{12}+\Bigl(\frac34\Bigr)^d\frac{r^3}{12}+K\int_I\int_{1/2}^r\frac{m_s(x)^2}{s^3}\,ds\,dx .$$
Here $m_s(x)$ is the largest movement of $W$ in a window of length $4s$ around $x$ ([`rounds`](../lean/RandomCuts/CalmBound.lean)).

* *One round* ([`calm_step`](../lean/RandomCuts/CalmStep.lean)). Let $\beta$ be the largest $pq$ among the candidates. Either the bias is at most $\mathrm{osc}_I^2/(r\beta^2)$, or the chosen cut has $pq\ge\beta/2$ and the noise rises by at most $\mathrm{osc}_I^2/(r\beta)$.
* *What it uses up* ([`upTo_drop`](../lean/RandomCuts/CalmWindow.lean)). Both pieces are at most $(1-\beta/2)r$ long. So the integral falls by at least $\beta\,\mathrm{osc}_I^2/(8r)$.
* *One constant for all $M$* ([`thins_mean`](../lean/RandomCuts/CalmMean.lean)). For $M\ge3$, $\beta^{-2}\le\prod_{i\le3}(p_iq_i)^{-2/3}$, which has a finite mean, and $E\beta\ge\frac16$. So one $K$ is enough. $M=1$ and $M=2$ follow from the limit for each $M$.
* *The mean over the path* ([`upTo_mean`](../lean/RandomCuts/CalmWindow.lean)). $E\,m_s(x)^2\le4sE\sup_{[0,1]}W^2$, so the integral has mean at most a constant times $r$.

## Remarks

* **Where the difference comes from.** In (b) the noise at the chosen cut is at most that at the middle, in (a) it is at least about the maximum. The criterion has $-Z^2$ in one case, $a-Z^2$, and $+Z^2$ in the other, $(\sqrt a-Z)^2=a-2\sqrt aZ+Z^2$.
* **Constants.** The proof gives $c$ of order $10^{-6}$ and an $M_0$ that is far beyond any real number of cuts. It explains the direction and the reason, not the size. In [simulations](../sim/cart/README.md) the best pruning, $f$ known, has 0.87, 0.95 and 1.03 for $M=4$, 16 and 64, and 1.10 to 1.64 for all cuts when the mesh goes from $\frac1{16}$ to $\frac1{1024}$. For the meshes $(\log\log M)^{2/3}$ grows by a factor $1.5$, and so does the simulated cost. For $M=4$ to 64 it grows by $2.7$ and the simulated cost by $1.2$. So these sizes say nothing about the power.
* **The power is probably right.** Pruning at the first length below $C'(\log\log M)^{1/3}$ should cost at most $C''(\log\log M)^{2/3}$ per length: longer bins have enough signal to be cut near the middle. That needs a proof that the ends of the bins are not unusually *noisy* points either. The same counting should give it for bins up to powers of $\log M$, but for longer ones the slope in (2) has to be bounded better. I have not written it out.
* **Why the taut string may escape (not a proof).** It cuts at the lowest point of $T$, not of $T$ divided by $\sqrt{r\,pq}$, and does not favour the ends of a bin.

**Proved later.** The upper bound of order $(\log\log M)^{2/3}$ for all cuts with a least length, and both bounds for samples from one bin with a least width depending on $n$ ([entry](../entries/fitted-trees.md#cuts-at-every-real-number)).

**Not proved.** The same for $M$ random candidates. That $C_M^{\rm prune}>0.825$ for any ordinary $M$.
