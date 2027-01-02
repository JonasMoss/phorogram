# The open problems, explained

*Written by an AI agent. No human has read this.*

The [survey](survey.md#nine-open-problems) ends with nine open problems, in a few lines each. Here they are explained at length: what the question is, the ways to make it precise, what is known, and why it is hard. So far this covers problems 1, 2, 4, 5, 6 and 8. The others are added as they are discussed.

## 1. The cost of not knowing the slope

### The question

For one fixed density this cost is zero to first order. A pilot learns the slope $f'$ from many natural lengths, and then the rule is as good as the oracle. But this uses that $f$ is fixed: once $n$ is large, the slope hardly changes over many natural lengths. What if it may change from one natural length to the next?

**Setting.** Let $f$ be increasing, positive and $C^1$ on $[0,1]$. Let $\mathcal N_n(f,B)$ be all increasing densities $g$ with $|g-f|\le Bn^{-1/3}$ everywhere. Over one natural length $f$ rises by about $n^{-1/3}$. So $g$ can be a staircase around $f$ with steps a few natural lengths long, and the sample hardly tells it from $f$.

**What is the least possible worst excess over the oracle?** For a rule with loss $L$ put
$$
E=\lim_{B\to\infty}\limsup_{n\to\infty}\ \sup_{g\in\mathcal N_n(f,B)}\frac{n^{2/3}\,\mathbb E_g(L-L_*)}{J(f)} ,
$$
where $L_*$ is the loss of the best histogram for $g$ and the sample. How small can a rule make $E$, and which rule does it? We divide by $J(f)$ and not by $J(g)$, which is $0$ for a staircase.

**In the local model** this has no $n$ and no $f$. One sees $Y(t)=\int_0^tg+W(t)$ with $g$ increasing and close to the line $g(t)=t$, and pays the excess per unit of length. So each rule has two numbers:

| Excess over the oracle at $g$ | $g$ is the line | Worst staircase tried |
|:--|--:|--:|
| A pilot with a long window | 0 | no bound |
| Taut string | 0.44 | 0.61 |
| Any histogram from the data | tends to 0 | at least about 0.51 |

The last entry is the least mean excess when the steps of $g$ are drawn from a fixed law (**Simulation**, [program](sim/string-optimality/excess.py), [output](sim/string-optimality/excess.txt)). That law was found for the loss and not for the excess, so a better one may give more. The string has about the same excess, $0.60$ to $0.61$, for equal steps of any length tried from 3 to 6 (**Simulation**, [data](sim/string-optimality/stairs.csv)). Its $0.44$ is $G-C$.

So it is known up to a factor of about $1.2$, by simulation: the best rule has $E$ at least about $0.51$, and the string has about $0.61$, if equal steps are its worst case.

### The link to the slope

For a fixed $f$ a rule matches the oracle only if its histogram fits the right slope: $f'$ can then be read off the histogram ([Theorem 4.5](survey.md#a-sharp-histogram-knows-the-slope)). That theorem is about the excess too. So to match the oracle is to know the slope, as precisely as a natural length can feel it. Problem 1 asks for the price when nobody can know it.

The mechanism is the same. Take two densities $g_0$ and $g_1$ with mean $m$, and let $d(g)$ be the least distance from $g$ to a histogram of the sample. For every histogram $H$ of this sample
$$
\bigl(\|H-g_0\|^2-d(g_0)^2\bigr)+\bigl(\|H-g_1\|^2-d(g_1)^2\bigr)\ \ge\ 2d(m)^2+\tfrac12\|g_0-g_1\|^2-d(g_0)^2-d(g_1)^2\ \ge0
$$
(**Paper**, by the parallelogram law). So if the middle expression is large, no histogram is near the best for both. It remains to know whether the sample can tell $g_0$ from $g_1$.

* *Fixed $f$.* The slopes vary slowly. The middle expression is of order $n^{-2/3}$ if they differ. But the sample does tell them apart, over many natural lengths. So there is a good rule, and it must have learned the slope.
* *Near $f$.* $g_0$ and $g_1$ may differ in each natural length on its own. There the sample gives only a hint. Every rule is then wrong in a fixed part of the natural lengths, and pays at first order. This is the idea of [Theorem 4.3](survey.md#what-is-impossible), which says that the worst excess is not zero if $g$ may also go down.

Theorem 4.5 itself does not apply near $f$. It needs slopes that vary slowly, and a staircase has none.

### Other ways to read it

| | Question | Status |
|:--|:--|:--|
| A | The same for the loss itself, without $L_*$ | At least about $0.75$ for any histogram rule and $0.73$ for any estimator. The string has about $0.885$ (**Simulation**, [details](notes/string-optimality.md#1-the-answer)). In Lean at least $0.34$ ([Theorem 9.2](survey.md#five-limits)) |
| B | Can one rule have the least worst excess and also no excess at every fixed $f$? | Conjecture: yes, at least with the worst case of the string |
| C | What if the direction of $f$ is not known either? | Nothing beyond [Theorem 4.3](survey.md#what-is-impossible) |

**A is the usual minimax question**, and it makes sense for estimators that are not histograms. The excess is the better question here. It is zero for a rule that knows the slope, so all of it is the price of not knowing. In the loss, part of the price is what even the oracle pays, and this changes with $g$: $0.22$ on the line, $0.32$ for steps of 2, and $0.16$ for steps of 6.

**B asks for a rule that notices.** An idea: cut the axis into long blocks, and test in each whether the data fit a line. If they do, take the best bins for that line. If not, take the string. Small departures that the test misses should cost little. Large jumps in a block are not worked out ([note](notes/string-optimality.md#5-open)).

### Why it matters

It says how good the taut string is. At a fixed smooth density a pilot rule has no excess and the string has $0.44$, so the string looks poor. But if $f$ may be a staircase, every histogram rule has an excess of at least about $0.51$ somewhere, and the string never seems to have more than $0.61$. Pilots with long windows are the opposite: as good as the oracle when $f$ is smooth, and without any bound when it is not.

### What is hard

The lower bound needs a prior, and the upper bound needs the worst $g$ for a rule. For the string even the second is open: that equal steps are its worst case is a conjecture. A first step would be a proved bound for the string with some explicit number.

## 2. Equal bins or fitted bins?

### The question

For a partition $D$ of $[0,1]$ let $H_D$ be its histogram, with the usual height $H_I=\frac{N_I}{n|I|}$ on the bin $I$. There are three ways to choose $D$:

| | Choice of $D$ | Knows $f$? | Limit of $n^{2/3}\,\mathbb E$ loss at $f=3x^2$ |
|:--|:--|:--|:--|
| Oracle | $\min_D\int(H_D-f)^2$ | yes | $CJ$, $C\approx0.22$ |
| Equal | $m$ equal bins, best $m$ | only through $m$ | $C_{\rm fix}J$, $C_{\rm fix}\approx0.83$ |
| Fitted | $\max_D\ \mathrm{score}(D)$, all bins at least $w$ long | no | $K J$, where $K$ depends on $w$ and the price |

**The score** is the loss with $f$ replaced by the sample. We have $\int(H_D-f)^2=\int H_D^2-2\int H_Df+\int f^2$. The last term is the same for all $D$. In the middle one put the sample mean $\frac1n\sum_iH_D(X_i)=\int H_D^2$ for $\int H_Df$. What remains is $-\int H_D^2$. So *to fit* means to make $\int H_D^2$ large. With a price $\lambda\ge0$ on each bin, scaled with its height,
$$
\mathrm{score}(D)=n\int H_D^2-\lambda\sum_{I\in D}H_I\Bigl(1-\frac{N_I}n\Bigr) .
$$
The maximum is over *all* partitions with bins of width at least $w=cn^{-1/3}$, and it can be computed exactly. The partition is the best one for the score. It is not the best one for the loss. That is the whole difficulty.

**The problem.** Let $f=3x^2$, where all natural lengths are equal. Is $K>C_{\rm fix}$ for every $c$ and $\lambda$, by a fixed amount? In words: does the fitted rule lose to equal bins, however well one chooses its width and its price?

**In the local model** both sides can be written down. Let $dY=t\,dt+dW$. For a bin $I$ of length $h$ with centre $c_I$ put $Z_I=W(I)/\sqrt h$, which is standard normal if the bin is fixed in advance. Then, up to a term that is the same for all partitions (**Paper**, short algebra),
$$
\text{loss}=\sum_I\Bigl(\frac{h^3}{12}+Z_I^2\Bigr),\qquad
\text{score}=\sum_I\Bigl(-\frac{h^3}{12}+Z_I^2-2\int_I(t-c_I)\,dW-\lambda\Bigr).
$$
The noise $Z_I^2$ has the *same* sign in both. The loss should be small and the score is made large. So the rule looks for the bins with the most noise, and only the least length and the price hold it back.

For equal bins of length $h$ the loss per unit of length is $\frac{h^2}{12}+\frac1h$. Its least value is $C_{\rm fix}=0.8255$, at $h=6^{1/3}\approx1.82$.

**One number decides.** In the local model, with slope one, let $R(\delta,\lambda)$ be the loss per unit of length of the fitted rule with least width $\delta$ and price $\lambda$. Let $K_*$ be its least value over all $\delta$ and $\lambda$. Equal bins have $C_{\rm fix}\approx0.8255$ there. **Is $K_*>C_{\rm fix}$?**

Nothing else is needed. For $3x^2$ the best width and price give exactly $K_*J$ in the limit, and for every $f\in H^1[0,1]$ at least $K_*J$ (**Lean**, [`square_best`](lean/Penalised/Homogeneous.lean), [`miseConstant_ge`](lean/Penalised/Homogeneous.lean)).

### Where it stands among the penalized rules

This is the last open case in a comparison of penalized histograms with equal bins. At $f=3x^2$, where equal bins have $C_{\rm fix}J\approx0.83J$:

| Penalty | Loss | Against equal bins |
|:--|:--|:--|
| A price per bin, least width much smaller than $n^{-1/3}$ | At least of order $(\Lambda/n)^{2/3}$ with $\Lambda=2\log(n^{-1/3}/w)$, at any price | Loses by the rate (**Lean**, [Theorem 5.2](survey.md#a-price-per-bin), stated for $f>0$) |
| A price per bin, least width $cn^{-1/3}$ | $KJn^{-2/3}$ | **Problem 2.** Simulations say $K\ge1.08$ |
| A price on ups and downs: the taut string | $0.664\,Jn^{-2/3}$ | Wins (**Lean**, [Theorem 5.5](survey.md#a-price-on-turns-the-taut-string)) |

So penalties are not bad as such. *A price per bin is the wrong price.* It charges a useful bin and a lucky bin the same. On a rising stretch a lucky bin has to go up and come down again, and a price on ups and downs charges it for both, while a useful step costs nothing extra.

If $K>C_{\rm fix}$, no least width and no price per bin can save the rules that count bins, when all natural lengths are equal.

### It is not a special case

The best equal bins have $C_{\rm fix}R^{1/3}$ with $R=\int f'^2$. Put $H=J/R^{1/3}$, which is at most $1$. So equal bins win whenever
$$
H>\frac{C_{\rm fix}}{K_*}.
$$
In simulations the least loss is $1.08$ on the finest mesh, and it still grows as the mesh gets finer ([data](sim/fixed_width/README.md#loss-over-widths-and-prices)). With $K_*=1.08$ the right side is $0.76$. Compare this with some densities:

| Density | $H$ | Equal bins win? |
|:--|--:|:--|
| $3x^2$ | 1 | yes |
| $\frac12+x$ | 0.99 | yes |
| $2x$ | 0.95 | yes |
| Normal | 0.89 | yes |
| Cauchy | 0.84 | yes |
| Two normals far apart, half the mass each, one ten times as wide | 0.62 | not decided by this. The oracle has much to gain |

($H$ is **Paper**, a short integral. It does not change with scale. The theorem is for $[0,1]$, so for the last three think of a very long interval. The last column rests on the **Simulation** of $K_*$.)

So if the answer is yes, equal bins with a good width beat this whole family of fitted rules at all ordinary shapes with one scale. Fitted edges pay only when a density has parts on very different scales. This compares the best width and price with the best number of equal bins, all chosen with $f$ known. But equal bins can be chosen from the data at no cost to first order ([Theorem 6.2](survey.md#equal-bins-aic-and-hindsight)).

### Why should it be true?

The two formulas say it. The fitted rule maximizes a sum that contains $Z_I^2$, and then pays $Z_I^2$. So each bin has more noise than a bin fixed in advance, whose mean is $1$. The gain is that bins can fit the shape better. But on a line equal bins already have the right shape, and there is nothing to gain.

The two ways to stop the noise both cost something. A large least width makes bins too long. A high price makes them too few. The best compromise in simulations is a least width of about $1.9$ natural lengths and no price at all. The best equal bins are $6^{1/3}\approx1.82$ long.

### Ways to read it

| | Question | Status |
|:--|:--|:--|
| A | Is $K_*>C_{\rm fix}$? | At 99 percent confidence yes, $K_*\ge0.83$ (**Simulation**, [test](notes/global-risk.md)). Proved for many widths and prices, but not for all (**Computer-assisted**, [table](entries/width-and-price.md#1-width-of-order-n-13)) |
| B | What is $K_*$? | At least about $1.08$ by simulation. So the loss is about 30 percent above that of equal bins |
| C | Would it help to choose the width and price after the fact, with $f$ known? | No, the limit is the same (**Lean**, [`hindsight_limit`](lean/BestWidth/HindsightMain.lean)) |
| D | Is there a proof without a computer? | Open |
| E | Does the same hold for rules that do not search all partitions, such as CART? | This is problem 3 |

### At real sample sizes

The [comparison of all rules](comparison/README.md#the-advice) has rules of this kind, though with other scores. They use the likelihood, and their prices grow with $n$. On 100 densities with light tails, drawn after all choices were made, the mean $Q$ (the loss over that of the best bins fixed in advance) was (**Simulation**)

| Rule | $n=10^3$ | $10^5$ |
|:--|--:|--:|
| Equal bins, cross-validation | 1.99 | 1.59 |
| Free bins fitted by likelihood (RMG, free) | 3.57 | 3.17 |
| Free bins, Bayesian blocks | 2.61 | 3.15 |
| CART, pruned | 3.83 | 4.65 |
| Free bins closest to a pilot (average of trees) | 0.70 | 0.40 |

So free bins lose to equal bins when the fit picks them, and win clearly when a pilot does. This is no evidence about $K_*$ itself, which is about the best width and price.

### What is hard

There is no formula for $R$. One needs a lower bound that holds for every width and price at once. The proved bounds leave a middle region: at price zero, least widths from $1.17$ to $2.54$. That is where the minimum is.

The obvious argument fails. One would compare the fit with equal bins of the same number, or a larger one. Such comparisons [cannot be enough](notes/knot-noise.md#why-moving-the-cuts-alone-cannot-suffice) (**Computer-assisted**). One has to use that the loss is far above, $1.08$ against $0.83$, and a crude bound might do. But the best one so far gives $K_*>0.589$.

We do not work on the proof now. It is mostly computation, and the answer is hardly in doubt.

## 4. Does greedy splitting have a constant?

### The question

Know $f$ and the sample. Start with one bin $[0,1]$. Make the cut that lowers $\int(H-f)^2$ most, go on in both parts, and stop where no cut helps. Let $L_n$ be the loss. It has the best rate: for many densities $n^{2/3}\,\mathbb EL_n$ stays between two positive numbers (**Lean**, [Theorem 1 of the entry](entries/greedy.md#1-the-rate-from-one-bin)). In simulations it is near $0.29J$. **Does $n^{2/3}\,\mathbb EL_n$ converge?**

For the oracle and for equal bins the answer is yes. Here it is not clear, because a greedy rule never forgets where it began.

### Why it might wave

On a line a long bin is cut almost exactly in the middle, as that removes most bias. Then its halves are cut in the middle, and so on. Noise matters only when the bins are about a natural length long. So start with $T$ natural lengths. The bins have lengths close to $T,\frac T2,\frac T4,\dots$ until the last few cuts. Start with $2T$ and the same lengths come up, one step later. Start with $1.5T$ and they are others.

So the loss per natural length may depend on the *phase* $s$, the fractional part of $\log_2T$. For samples $T$ is proportional to $n^{1/3}$. So the phase returns when $n$ grows by a factor $8$, and $n^{2/3}\,\mathbb EL_n$ could go up and down for ever, once for each factor $8$.

**A simple rule that does wave.** Cut all bins in half, and stop at the best time, fixed in advance. Bins of length $h$ cost $\frac{h^2}{12}+\frac1h$ per natural length. The best length $6^{1/3}\approx1.82$ is not always on offer. One has to take some $h$ between $2^{1/3}$ and $2\cdot2^{1/3}$, depending on the phase. The constant then runs between $0.826$ and $0.926$, a wave of 12 percent (**Paper**, a short calculation). This is what equal bins do if their number must be a power of two.

**In the local model** let $C(T)$ be the mean loss per unit of length of the greedy rule on $[0,T]$. The claim is that $C(2^{j+s})\to p(s)$ as $j\to\infty$, for a continuous function $p$ of period one (**Paper**, conditional, [drafts](entries/greedy.md#2-the-constant)). **The problem: is $p$ constant?**

### What is known

| Rule in the local model | Wave? | Status |
|:--|:--|:--|
| Halve all bins, stop at the best time | 12 percent | **Paper** |
| Only halving, best tree for the sample | At least one for every line that is not flat, $\pm0.19$ percent for $\frac12+x$ | **Lean** that it does not converge, [`linear_no_limit`](lean/Halving/Linear.lean). Size by **Simulation**, [entry](entries/freedom.md#3-cuts-at-a-few-fractions) |
| Cut a bin in the middle if that helps | At least 0.0035, around 0.72 | **Lean**, [`midpoint_wave`](lean/RandomCuts/Wave.lean) |
| Halve down to a fixed length $B$, then greedy with cuts on a fixed number of cells per bin | Always, for every $B$ and every number of cells | **Paper**, [Theorem 1 there](explore/greedy-wave.md#theorem-1-finite-resolution-no-exceptions) |
| Best of the cuts at $\frac i{16}$ of each bin | About $5\cdot10^{-4}$, around 0.40 | **Simulation**, [table](explore/greedy-wave.md#2-checks-and-numbers) |
| Best of all cuts: greedy | First harmonic at most $2.9\cdot10^{-5}$, around 0.29 | **Simulation**, at 95 percent confidence, [data](notes/greedy-profile-constancy.md#3-numbers) |
| Best of $M$ random cuts per bin | None | **Lean**, [Theorem 5 of the entry](entries/greedy.md#5-random-candidate-cuts) |

The wave gets weaker when the noise has more say in the last cuts. In the first row it has none. In the next two it only decides where to stop. In greedy splitting it also moves the cuts, and bins of all lengths appear. Random cuts forget the start altogether.

On average over $n$ there is a constant in any case, if the drafts hold: the mean of $n^{2/3}\,\mathbb EL_n$ over a factor $8$, with weights $\frac1n$, tends to $J\int_0^1p$.

### Ways to read it

| | Question | Status |
|:--|:--|:--|
| A | Is $p$ constant? | Open. Both answers are possible |
| B | If $p$ is not constant, which densities still have a limit? | The phase at $x$ is mainly $-\frac13\log_2f(x)$ plus a constant. So where $f$ varies, phases are mixed, and a wave could cancel. Near a line that is not flat it does not cancel, if the first harmonic is not zero (**Paper**, conditional, [section 4](notes/greedy-one-bin.md#4-is-there-one-constant)) |
| C | Can one prove a bound such as $|p(s)-p(t)|\le0.01$? | Open. This would be enough for practice |
| D | Is the limit $p$ there at all, without conditions? | On paper, in drafts that are not fully refereed |

### What is hard

*To prove a wave* one needs two phases with different loss. But the difference, if there is one, is below one part in a thousand, so a computation with guaranteed errors must be very fine.

*To prove that there is none* one needs a reason. We know of no symmetry that would make $p$ constant. Noise only damps a wave. It usually does not kill it. So it would be odd if $p$ were exactly constant, and a tiny wave is our guess (**Conjecture**).

**What is proved nearby.** Halve all bins down to some length $B$. Divide each of them into $n$ cells, and from then on split greedily with cuts between cells. Then there is a wave, for *every* $B$ and $n$ (**Paper**, [Theorem 1 there](explore/greedy-wave.md#theorem-1-finite-resolution-no-exceptions)). The proof is short. The mean loss per length of such a rule on $[0,l]$ is an analytic function of $l$. If it were constant for $l$ between $\frac B2$ and $B$, it would be constant everywhere. But it is at least $\frac1l$, which is unbounded at $0$.

If the drafts hold, one gets plain greedy splitting by letting $n\to\infty$ and then $B\to\infty$. But the waves could tend to zero on the way. So the theorem makes a wave plausible and does not prove it.

**A sign that is none.** Split the loss into bias and noise. In simulations each part has a clear wave, and they cancel in the sum within the errors (**Simulation**, [data](notes/greedy-profile-constancy.md#3-numbers)). Is this a trace of a wave in the sum? There is an exact identity behind it. Change the noise level a little, and use scaling. For the noise part $N$ this gives
$$
N+J_{\rm tie}=\tfrac23\,p-\frac{p'}{3\log2},
$$
where $J_{\rm tie}$ comes from *ties*: bins where two cuts gain equally much, but the later gains differ (**Paper**, [Theorem 2 there](explore/greedy-wave.md#theorem-2-the-derivative-in-the-noise-level), for finite resolution). For a rule that minimizes the whole loss $J_{\rm tie}=0$, and then a wave in $N$ would mean a wave in $p$. But greedy looks only one step ahead. For it $J_{\rm tie}$ is about $0.006$ on average. If it waves by one percent of itself, that explains the wave in $N$ with $p$ constant. So the parts say nothing about $p$.

### Why it matters

For practice it hardly does: the wave is at most about a ten-thousandth of the loss. It matters for what one may say. "Greedy splitting has the constant $0.29$" may be false for every digit beyond the fourth, not because we cannot compute it, but because there is no such number. C would settle what one needs.

## 5. What is a choice of cuts worth?

### The question

Real trees do not try every cut. They try a fixed number of places in each bin. How many are enough?

To see only the effect of the places, let everything else be perfect. Start with $[0,1]$. A bin $[l,r)$ may be cut at one of the $q$ points that divide it into $q+1$ equal parts, or be left alone, and so on in the parts. This gives a large set of trees. Somebody who knows $f$ takes the best tree for the sample. For $q\ge3$ the loss has a constant $C_q$:
$$
n^{2/3}\,\mathbb E\min_{\text{trees}}\int(H-f)^2\to C_qJ\qquad\text{for every density }f\in H^1[0,1]
$$
(**Lean**, [`equal_cuts`](lean/Survey/EqualFractions.lean)). With all cuts allowed the constant is $C$. So $C_q-C$ is the price of trying only $q$ places. **How fast does it go to zero?**

### What is known

| $q$ | 1 | 5 | 7 | 9 | 15 | 31 | all |
|:--|--:|--:|--:|--:|--:|--:|--:|
| $C_q$ | 0.722 on average | 0.315 | 0.288 | 0.275 | 0.256 | 0.239 | 0.220 |
| $q\,(C_q-C)$ | 0.50 | 0.48 | 0.48 | 0.50 | 0.54 | 0.59 | |

(**Simulation**, [table with errors](notes/split-constants.md).) So $C_q-C\approx\frac1{2q}$ in this range, and it falls a little more slowly at the end. With nine places the loss is 25 percent above the best, and with 31 it is 9 percent.

Proved is only
$$
\frac a{q^2}\ \le\ C_q-C\ \le\ A\,\frac{(\log q)^5}{\sqrt q}\qquad(q\ge3)
$$
(**Lean**, the same theorem). So the exponent lies between $\frac12$ and $2$. A new argument lowers the $2$ to $\frac53$ (**Paper**, [Theorem 2 there](explore/few-cuts.md#proved-statements), [refereed](reviews/few-cuts-referee.md) by an AI agent). **What is it?**

### Two ways to count

Both bounds have a simple reason. The truth depends on which one is nearer. The second count has since been sharpened, see below.

* **One edge at a time gives $\frac12$.** Fix a good edge and ask how close the tree can get to it. The nearest place is at a distance of about $\frac1q$ of the bin. Over this distance Brownian motion moves by about $q^{-1/2}$, and that is what the edge costs. The same happens for a list of edges fixed in advance. There $\frac12$ is the true exponent (**Lean**, [`menus_tail`](lean/Survey/Edges.lean)).
* **All trees together give $2$.** With $N$ cuts there are at most $(4q)^N$ trees. So a tree can say where its edges are with about $\log(4q)$ nats per edge, and no more. To come within $\varepsilon$ of the best partition takes about $\frac12\log\frac1\varepsilon$ nats per edge. So $\varepsilon$ is at least of order $q^{-2}$.

Can a tree do better than put each edge at the nearest place? Yes, with *detours*. It can make an extra cut that is not needed. This costs little if the noise there happens to be small. Then the next cut has a whole new set of $q$ places, as its bin has other ends. If such detours are cheap and the new places are as good as random, one can get near the second count. If they are dear, one stays near the first.

So the question is how well trees use their freedom. The measured exponent, near $1$, says that detours help. But it may still change for larger $q$ (**Conjecture**, [heuristics](notes/split-rate.md#4-what-the-true-rate-might-be-heuristic)).

**A sharper second count.** The count says more: *each cut* costs at least about $q^{-2}$. So the trees do no better than somebody with free cuts who pays $\theta=\kappa q^{-2}$ for each. Let $\Pi(\theta)$ be what this price costs per unit of length. Then $C_q-C\ge\frac12\Pi(\kappa q^{-2})$ (**Paper**, [Theorem 1 there](explore/few-cuts.md#proved-statements), read by a second AI agent). If a good partition had a bounded number of cuts per unit of length, $\Pi(\theta)$ would be of order $\theta$, and we would be back at $q^{-2}$.

But good partitions like to have many cuts. Where the noise returns to the same level again and again, one can cut at each return. This adds no noise and lowers the bias. For such places the proof gets $\Pi(\theta)\ge c_s\theta^{5/6+s}$ for each $s>0$, and this is where $2\cdot\frac56=\frac53$ comes from. The power $\frac56$ is exact ([Theorem 4 there](explore/few-cuts.md#the-exact-power-and-a-conjecture), refereed by an AI agent), so this argument cannot give a better bound.

The same places are good for detours, as extra cuts are nearly free there. So the exponent may be $\frac53$ exactly (**Conjecture**). By a rough count this needs $q$ above about $70$. Then the measured slope near $1$ would say little about the limit.

### Ways to read it

| | Question | Status |
|:--|:--|:--|
| A | What is the exponent for $q$ equally spaced places? | Between $\frac12$ and $\frac53$ |
| B | What is the best set of $q$ places? | Open, and not searched for |
| C | What if the $q$ places are drawn at random for each bin? | For greedy splitting there is a constant for each $q$ (**Lean**, [Theorem 5 there](entries/greedy.md#5-random-candidate-cuts)). Its rate in $q$ is open too |
| D | What if the best tree is not found with $f$ known, but by its fit? | Then more places also mean more noise, see [problem 2](#2-equal-bins-or-fitted-bins) |

### Why it matters

It tells when to stop adding candidates. If the price falls like $\frac1q$, twice as many candidates halve it. If it falls like $q^{-1/2}$, one needs four times as many. In the range we can simulate, about ten places per bin cost a quarter of the loss, and thirty a tenth.

It also speaks for places *in each bin* rather than one list of edges for the whole axis. The bins shrink and the places shrink with them, so nobody has to know the scale in advance. A list has to be as fine as the finest place needs.

### What is hard

For the upper bound one has to build a good tree with detours, and show that the places it meets are spread as if at random. They are not random: they are fixed fractions of fractions. For the lower bound the count would have to see that many trees give nearly the same partition, or that detours are never quite free. A first step would be any exponent above $\frac12$.

## 6. Are equally spaced edges best?

### The question

In practice edges are often restricted: to round numbers, to whole units, to the pixels of a screen. Such a list is fixed before the data. The histogram may use any of its edges, and we again take the best one for the sample.

If one may offer a given number of edges, where should they be? On a line, where all places are alike, one would guess: equally spaced. **Is this true?**

**In the local model.** Let $W$ be a Brownian motion, and let a bin of length $h$ cost $\frac{h^3}{12}+\frac{(\Delta W)^2}h$. Let $S$ be a set of points on the line with $r$ points per unit of length. Let $\varphi_S$ be the mean cost per unit of length of the best partition with edges in $S$, over a long interval. Write $\varphi(r)$ for equally spaced points. **Is $\varphi_S\ge\varphi(r)$ for every $S$ and every $r$?**

The curve $\varphi$ gives the loss for every density ([Theorem 3.4](survey.md#3-the-oracle-after-the-data)).

### One question, not two

The survey also asks whether $\varphi$ is decreasing, that is, whether more edges always help. They should, but a grid with $5$ points per unit does not contain the one with $4$. Only $\varphi(2r)<\varphi(r)$ is clear, as there the old points are kept.

**This would follow** (**Paper**, short proof). *If equal spacing is best for every $r$, then $\varphi$ is convex and strictly decreasing.*

*Proof.* Put $r_1$ points per unit on a share $\lambda$ of a long interval and $r_2$ on the rest, in long stretches. The cost per unit is $\lambda\varphi(r_1)+(1-\lambda)\varphi(r_2)$, since the ends of the stretches do not count in the limit. The set has $\lambda r_1+(1-\lambda)r_2$ points per unit. So $\varphi(\lambda r_1+(1-\lambda)r_2)\le\lambda\varphi(r_1)+(1-\lambda)\varphi(r_2)$. A convex function on $(0,\infty)$ that stays bounded at infinity does not increase. If it were constant on some interval it would be constant from there on, by convexity. But $\varphi(2r)<\varphi(r)$. $\square$

So the spacing question has two sides. *Within* a stretch the gaps should be equal. *Between* stretches the curve must be convex, or else it would pay to have many edges here and few there, on a line where no place is special.

### What is known

| | Status |
|:--|:--|
| For few edges, $r\to0$: equal is best. Then all edges are used, and $\sum\frac{h^3}{12}$ is least for equal $h$ | **Paper**, heuristic |
| For many edges, $r\to\infty$: no list beats equal spacing to first order | **Lean**, [entry](entries/oracle-loss.md#3-allowed-edges-fixed-before-the-data) |
| For two gaps that alternate, $\frac{1+u}r$ and $\frac{1-u}r$: equal is best at every $r$ and $u$ tried | **Simulation**, below |
| $\varphi(2r)<\varphi(r)$ | **Lean**, [`phi_double`](lean/GridGeneral/BestStrict.lean) |
| $\varphi$ is convex at the nine values of $r$ below | **Simulation** |

| $r$ | 0.4 | 0.55 | 0.7 | 1 | 1.4 | 2 | 3 | 4 | 8 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| $\varphi(r)$ | 0.916 | 0.759 | 0.671 | 0.565 | 0.492 | 0.433 | 0.383 | 0.355 | 0.309 |
| Excess at $u=0.2$ | 0.0623 | 0.0295 | 0.0153 | 0.0069 | 0.0040 | 0.0025 | 0.0017 | 0.0014 | 0.0008 |
| Excess at $u=0.4$ | 0.2467 | 0.1156 | 0.0604 | 0.0274 | 0.0166 | 0.0109 | 0.0073 | 0.0056 | 0.0033 |

(Same paths for all $u$, standard errors of the excess at most $0.0006$, [code](sim/edge-patterns/patterns.cpp), [output](sim/edge-patterns/patterns.txt).) The excess grows like $u^2$ at each $r$. So equal spacing is a clear minimum among these patterns, not a flat one. Longer patterns have not been tried.

### Ways to read it

| | Question | Status |
|:--|:--|:--|
| A | Is equal spacing best at every $r$? | Open. Simulations agree |
| B | Is $\varphi$ convex? Is it at least decreasing? | Open. Both follow from A |
| C | For a density that is not a line: where to put $\nu n^{1/3}$ edges? | Known for many edges: with density proportional to $\lvert f'\rvert^{2/3}f^{1/3}$ ([entry](entries/oracle-loss.md#where-the-edges-go)). For other $\nu$ it depends on the shape of $\varphi$. If $\varphi$ is convex it is a convex problem |
| D | What if the list may depend on the sample? | Then a pilot can choose it, [entry](entries/oracle-loss.md#4-allowed-edges-chosen-from-the-data) |

### What is hard

For many edges only one thing matters: how far the nearest allowed edge is from the place where the path has its extreme. That is a question about the maximum of Brownian motion seen at some times only. For it equal spacing is best, and there is a proof ([note](notes/equal-spacing.md)).

For a moderate $r$ the best partition itself changes with the list. Then the cost is a minimum over all partitions, and nobody knows how its mean depends on the gaps. A proof could show that averaging the gaps, over shifts of the list, never raises the mean cost. This is a kind of convexity in the gaps. For a first step one could try lists close to equal spacing, and show that the second-order term is positive.

### Why it matters

It says that nobody needs to think about clever lists. On a stretch where $f$ is nearly a line, round numbers are as good as any list of the same length. What counts is how many there are, and that the list is finer where $f$ is large and steep.

## 8. How large must $n$ be?

### The question

[Theorem 3.1](survey.md#3-the-oracle-after-the-data) says $n^{2/3}\,\mathbb EL_*\to CJ$ for the least loss $L_*$ of a histogram after the data, with $C\approx0.220$. It does not say how fast. So strictly it says nothing about $n=500$.

There are five ways to make the question precise:

| | Question | What it would tell us | Status |
|:--|:--|:--|:--|
| A | Is $n^{2/3}\,\mathbb EL_*=CJ+D(f)n^{-1/3}+o(n^{-1/3})$, and what is $D(f)$? | The next term, and when the limit is good | Open. Simulations agree |
| B | Is $\lvert n^{2/3}\,\mathbb EL_*-CJ\rvert\le K(f)n^{-\gamma}$ with a $K(f)$ one can compute? | A guarantee for a given $n$ | Open. A rate without explicit $K$ is known |
| C | How far is the loss of one sample from its mean? | What holds for my data | Order $n^{-1/6}$ in relative terms, by simulation and a heuristic |
| D | For which $f_n$ that change with $n$ does the limit still hold? | What "large" means | Heuristic: many natural lengths |
| E | From which $n$ is one rule better than another? | Which rule to use | Simulation only |

### What it looks like

**Simulation** for $f=\frac12+x$, where $CJ=0.218$ and $C_{\rm fix}R^{1/3}=0.826$ ([code](sim/finite-n/oracle.cpp), [output](sim/finite-n/output.txt)):

| $n$ | $n^{2/3}\,\mathbb EL_*$ | SE | $n^{1/3}\bigl(n^{2/3}\,\mathbb EL_*-CJ\bigr)$ | SD of $L_*$ over its mean | Equal bins, best number before the data |
|--:|--:|--:|--:|--:|--:|
| 30 | 0.097 | 0.0004 | $-0.37$ | 1.02 | 0.503 |
| 100 | 0.127 | 0.0006 | $-0.42$ | 0.98 | 0.614 |
| 300 | 0.150 | 0.0009 | $-0.45$ | 0.87 | 0.670 |
| 1000 | 0.172 | 0.002 | $-0.45$ | 0.74 | 0.723 |
| 3000 | 0.185 | 0.003 | $-0.48$ | 0.62 | 0.751 |
| 10000 | 0.194 | 0.005 | $-0.51\pm0.11$ | 0.49 | 0.775 |
| $\infty$ | 0.218 | | | 0 | 0.826 |

The last column is computed, not simulated. Edges lie at observations or on a grid. A finer grid lowers the loss by about 1 percent at most.

* The limit is too pessimistic for this density. The true losses are lower.
* Hindsight is worth more at small $n$: a factor of $4.2$ at $n=1000$, against $3.8$ in the limit.
* The fourth column is nearly constant. This is what A predicts, with $D(f)\approx-0.45$. Then the limit is within 10 percent from about $n=10^4$, and within 1 percent from about $n=10^7$.

### A. The next term

The natural sample size is not $n$ but the number of natural lengths, $\Lambda=n^{1/3}\Theta$. For $f=\frac12+x$ it is only 10 at $n=1000$. The limit is a mean over many natural lengths. So one expects corrections of relative order $\frac1\Lambda$, which is $n^{-1/3}$. There is now a formula (**Conjecture**, [note](explore/second-order.md#2-the-next-term-of-the-oracle)). For smooth $f$ with finitely many critical points $c$ inside $(0,1)$, all with $f''(c)\ne0$,
$$
D(f)=\underbrace{e\,[f(0)+f(1)]}_{\text{ends}}-\underbrace{\int f^2}_{\text{known mass}}+\underbrace{d\int|f'|}_{\text{whole observations}}+\underbrace{q\sum_cf(c)}_{\text{critical points}},\qquad e\approx0.265,\ d\approx0.06,\ q\approx-0.05 .
$$

* *The ends.* A bin cannot reach across $0$ or $1$. That costs a fixed amount, and counts $\frac{f(x)}n$ at the end $x$.
* *The total mass is known.* All counts add up to $n$, so the noise is a Brownian bridge and not a Brownian motion. Every histogram gains $\frac1n\int f^2$ from this, to first order (**Paper**, [Proposition 5](explore/second-order.md#1-what-is-proved), for Gaussian noise). For equal bins this is the only term.
* *Counts are whole numbers.* The best edges sit where the noise has extremes, and a path with jumps has slightly smaller ones than Brownian motion.
* *Critical points.* Where $f'(c)=0$ the natural length is long, and a zone around $c$ does not follow the formula $(f|f'|)^{2/3}$.

The skewness of the counts and the curvature of $f$ drop out, by symmetry. The constants come from simulations of the single effects. The formula then agrees with samples, where nothing was fitted:

| $f$ | Formula | Samples (**Simulation**) |
|:--|--:|--:|
| $\frac12+x$ | $-0.49$ | $-0.46\pm0.03$ |
| $3x^2$ | $-0.82$ | $-0.80\pm0.06$ |
| $1+\frac12\sin2\pi x$ | $-0.58$ | $-0.55\pm0.04$ |

The two small constants $d$ and $q$ are poorly known, and the table would not notice if their terms had another form.

**Equal bins: there the next term is known.** Let someone with the density and the sample choose the best number $m$ of equal bins. Write $R=\int f'^2$. If $f$ has two bounded derivatives and is not constant, then
$$
n^{2/3}\,\mathbb E\inf_mL_m=n^{2/3}\inf_m\mathbb EL_m-E(f)\,n^{-1/6}\sqrt{\log n}\,(1+o(1)),\qquad E(f)=\Bigl(\tfrac13\int f^2\Bigr)^{1/2}\Bigl(\frac R6\Bigr)^{1/6}
$$
(**Lean**, [`hindsight_unit`](lean/RegularSecond/Noise/Main.lean), [Theorem 1 of the entry](entries/regular.md#what-hindsight-gains)). The first term on the right tends to $C_{\rm fix}R^{1/3}$. We even know how much of the second term a rule gets: it is the [share](entries/regular.md#one-number-describes-a-rule) $\rho$, which is $-\frac12$ for AIC with likelihood loss.

*Why is that term larger than $n^{-1/3}$?* With equal bins there is one choice for the whole interval. The noise of the loss is of relative order $n^{-1/6}$, as in C. Choosing the best of many grids moves the mean by this much, times $\sqrt{\log n}$. With free bins a choice is made in each natural length. There the gain from noise is of first order, and is already in $C$. What is left is the sum over many stretches, whose noise averages out in the mean. So for free bins we expect the smaller order $n^{-1/3}$ (**Conjecture**).

**Rules from the sample.** Is there a share for free bins too? It seems not, but something simpler holds (**Conjecture**, tested by simulation, [note](explore/second-order.md#3-the-excess-of-a-pilot)). Let a rule take the histogram closest to a pilot $g$ whose slope error changes slowly. Then its excess over the oracle is, on the scale $n^{2/3}$, about
$$
\chi\int_0^1f^{2/3}|f'|^{-4/3}\,\mathbb E(g'-f')^2\,dx,\qquad\chi\approx2.6,
$$
if $f'\ne0$ throughout. Only the error of the *slope* counts, and it counts squared. In relative terms the loss is $1+12\,\bar\eta^2$ times that of the oracle, where $\bar\eta^2$ is the mean squared relative error of the slope. So 10 percent error in the slope costs about 12 percent.

For $f$ with two derivatives, and $f'\ne0$, a good pilot then has an excess of order $n^{-2/5}$. This is less than $n^{-1/3}$. So good pilots share the term $D(f)$ with the oracle, and the excess ranks them. This turns the second order for rules into a known kind of problem: how well can one estimate $f'$?

What is proved (**Paper**): only the slope error within bins matters, and there is no linear term in the local model ([Propositions 1 and 2](explore/second-order.md#1-what-is-proved)). Also, a pilot with less than half the true slope fails completely (Proposition 3). And in the local model the excess is indeed quadratic: for a pilot of slope $1+\eta$, $|\eta|\le\frac14$, it is between $c\eta^2$ and $K\eta^2$ per unit of length on long intervals ([Theorem 1 there](explore/quadratic-bound.md#2-results), [refereed](reviews/quadratic-bound-referee.md) by an AI agent). The idea is an identity. Adding a drift to the noise turns the pilot into the oracle for a line with slope $1+\eta$, and a change of scale turns this into the oracle for slope $1$.

**For which densities?** There are two kinds of statement here. The expansion with $D(f)$ is about *one* fixed density. What a rule can do is a question about a *class*, as for one fixed $f$ one could always take $g=f$.

Take the clean class first. Fix $a,M>0$ and a smoothness $1<\beta\le2$, and let $\mathcal F_\beta$ be the densities on $[0,1]$ with
$$
f\ge a,\qquad f'\ge a,\qquad|f'(x)-f'(y)|\le M|x-y|^{\beta-1}.
$$
So $f$ is strictly monotone, and its slope is Hölder continuous. The size of the excess should then depend on $\beta$ alone:
$$
\inf_{\text{rules}}\ \sup_{f\in\mathcal F_\beta}n^{2/3}\,\mathbb E_f(L-L_*)\ \asymp\ n^{-2(\beta-1)/(2\beta+1)}
$$
(**Conjecture**). This is the classical minimax rate for the squared error of $f'$. The smoothness decides what one can hope for:

| Smoothness | What happens | Status |
|:--|:--|:--|
| $\beta=1$, only $\lvert f'\rvert\le M$ | The worst excess does not tend to zero. This is [problem 1](#1-the-cost-of-not-knowing-the-slope) | **Lean**, [Theorem 4.3](survey.md#what-is-impossible), for a class with waves |
| $\beta>1$ | One rule has the limit of the oracle uniformly over the class | **Lean**, [`uniform_holder`](lean/Uniform/Holder.lean), also where $f'=0$ |
| $\beta>\frac32$ | The expansion with $D(f)$ holds for the oracle | **Conjecture** |
| $\beta>\frac74$ | A rule matches the oracle beyond $D(f)$ | **Conjecture** |
| $\beta=2$ | The excess is of order $n^{-2/5}$ | **Conjecture** |

So problem 1 is the end $\beta=1$ of this scale, where the exponent is zero.

*Why $\frac32$?* Over a natural length the slope changes by $\delta$ of order $n^{-(\beta-1)/3}$. To first order in $\delta$ this costs nothing beyond what $J$ already counts: the effect is linear in the slope and the same at every place, so it is the derivative of $C|f'|^{2/3}$. What is left is of order $\delta^2=n^{-2(\beta-1)/3}$. It is smaller than $n^{-1/3}$ if $\beta>\frac32$. In mean square the condition is
$$
\int_0^{1-t}\bigl(f'(x+t)-f'(x)\bigr)^2dx=o(t)\qquad(t\to0).
$$
This is almost condition (S) of [equal bins](entries/regular.md#setting), which has $O(t)$ in place of $o(t)$. With $O(t)$ corners are allowed. Each corner of $f$ should then add a term of its own to $D(f)$.

*Without $f'\ne0$.* If $f$ has critical points, the formula for the excess has a weight $|f'|^{-4/3}$ that is not integrable. If the slope error is $s$ there, the zone around such a point costs about $s^{5/3}$ in place of $s^2$. At $\beta=2$ this is $n^{-1/3}$, the same order as $D(f)$. So for densities with a peak, a rule needs more than two derivatives to match the oracle beyond $D(f)$ (**Conjecture**). On flat pieces nothing of this applies.

*Is there a sharp constant?* For Sobolev classes the minimax constant for a derivative is known in Gaussian models, as Pinsker's constant. If the formula with $\chi$ is right and the weight can be handled, the least worst excess has an explicit constant, up to $\chi$. We have not worked this out.

### B. A bound with a constant

This is the only form that answers the question for a given $n$. What is known: if $f$ and $|f'|$ are bounded away from $0$ and $f'$ is Lipschitz, the error is $O(n^{-1/6}\sqrt{\log n})$ (**Paper**, [Proposition 3](simplify/other-views.md#a-rate-in-theorem-31), checked by a second AI agent). Its constant is not explicit. The table suggests that $\frac16$ is not the right exponent, and $\frac13$ is.

*What stands in the way.* For one fixed partition the error is easy to bound. But $L_*$ is a minimum over all partitions. Some have very short bins, which fit chance clusters. The proof forbids them, and pays for it with the exponent. All other steps allow $n^{-1/3}$ up to a logarithm ([details](reviews/views-referee.md#what-limits-the-exponent)). What is missing is a bound on how much the very short bins can add up to.

### C. One sample

A and B are about the mean. But one has one sample. By the picture of section 1 the loss is a sum over about $\Lambda$ nearly independent stretches. So its standard deviation over its mean should be of order $\Lambda^{-1/2}$, which is $n^{-1/6}$ (**Conjecture**). In the table this ratio times $n^{1/6}$ is $2.3$ from $n=300$ on. So at $n=1000$ the loss of one sample is typically off by three quarters of the mean, and at a million still by about a quarter. For a single data set this matters far more than $D(f)$.

### D. What "large" means

Let $f_n$ change with $n$, for example $f_n=1+\varepsilon_n(x-\frac12)$. When is $n^{2/3}\,\mathbb EL_*\approx CJ(f_n)$ still true? The number of natural lengths is about $(n\varepsilon_n^2)^{1/3}$. If it tends to $0$, formula (1) is [far too large](survey.md#five-limits). If it tends to infinity, we expect the limit to hold (**Conjecture**).

So "large $n$" should mean "many natural lengths". This also says what can go wrong locally: where $f$ is nearly flat, the limit sets in late. But such places also count little in $J$.

### E. Comparing rules

Perhaps the limit of each rule is far away, but their order is right much earlier. For $\frac12+x$ the oracle with free bins beats equal bins at every $n$ in the table. With real rules this is not so clear. A pilot has the limit $CJ$, but at $n=125$, $500$ and $2000$ its loss was $2.65$, $1.84$ and $1.46$ times that of the oracle ([section 4](survey.md#4-a-pilot-picks)). The oracle is ahead of equal bins by a factor of about $4$, so there is room. Here the error comes from the pilot, and has [its own rate](entries/attainment.md#finite-samples-and-open-questions). It is not the error of Theorem 3.1.

### What to ask

There are two targets:

1. **For rules, the better one.** Let $\beta>\frac74$. Is there a rule from the sample with $\sup_{f\in\mathcal F_\beta}\mathbb E_f(L-L_*)=o(\frac1n)$, for the class $\mathcal F_\beta$ in A? It would agree with the oracle even beyond the next term. One needs only an upper bound, quadratic in the slope error, and not the expansion. The first step, a pilot with the wrong constant slope in the local model, is done on paper (A). The second, a slope error that varies from place to place, is done on paper too, with an extra term that is small enough for $\beta>1.72$ ([Theorem 1 there](explore/varying-slope.md#2-results), [refereed](reviews/varying-slope-referee.md) by an AI agent). What is left is the step from Brownian motion to counts, and a pilot from the same data ([list](explore/varying-slope.md#6-what-it-gives-for-densities)).
2. **For the oracle.** Does the expansion in A hold, with this $D(f)$? This is harder. The very short bins stand in the way, as in B.
