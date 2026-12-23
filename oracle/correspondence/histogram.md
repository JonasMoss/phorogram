*The envelope is of rather good paper, addressed in an extraordinarily precise hand. There are eleven pages inside, written in blue-black ink, with occasional interventions in red pencil. An entire additional calculation has been performed on the back of the envelope.*

---

**Institut für Angewandte Wahrscheinlichkeitsrechnung**  
*Abteilung für Histogramme und verwandte Irrtümer*  
Göttingen

**Meine lieben Freunde,**

I have now spent the better part of a fortnight with your Oracle manuscripts. My wife has asked me on three occasions whether I have finished with the little rectangles. I have told her on three occasions that I have.

I must confess that when you first described this undertaking to me, I considered it an agreeable exercise in the asymptotics of density estimation, suitable perhaps for a particularly industrious doctoral student.

I withdraw this assessment.

You have stumbled upon a rather beautiful corner of probability theory, and I am beginning to suspect that you have considerably underestimated the importance of what you have found.

You have also committed several acts of statistical heresy, some of which I wholeheartedly endorse.

Let us proceed in order.

## I. On the original question

Your original question is excellent.

How much does one gain by permitting a histogram to choose its intervals *after* seeing the very observations whose frequencies it will report?

This is the sort of question that ought to have been settled forty years ago. That it apparently was not should occasion some embarrassment among those of us who have spent forty years teaching the subject.

I particularly approve of your insistence that the height of each rectangle remain

\[
\widehat f_I=\frac{N(I)}{n|I|}.
\]

Under no circumstances relinquish this requirement.

The moment you permit the ordinate to be chosen independently of the empirical mass, you have wandered into the neighbouring department of approximation theory, where there are already quite enough people.

The result for regular histograms is most satisfactory. One may fuss about the origin and the width after inspecting the sample, and the leading asymptotic risk remains unchanged.

Then come the irregular histograms.

**Twenty-seven per cent!**

I checked that I had read the denominator correctly.

You mean that the leading risk of the sample-dependent irregular histogram is approximately twenty-seven per cent of that of the optimal irregular histogram whose intervals have been fixed in advance.

This deserves a considerably more prominent position in your exposition.

The numerical value is, of course, an estimate. The existence of the universal constant and the strict improvement are the mathematics. Kindly maintain this distinction even when speaking to journalists, deans and other persons constitutionally disposed towards decimal numbers.

## II. On your Brownian motion

I am particularly fond of the functional

\[
A(T)=\mathbb E\inf_{\mathcal P}
\sum_{I\in\mathcal P}
\left\{
\frac{|I|^3}{12}
+
\frac{(\Delta_I W)^2}{|I|}
\right\}.
\]

Here we have something worth studying in its own right.

The first term punishes the interval for being long. The second permits the interval to be long provided the Brownian motion has had the good manners to return sufficiently close to where it started.

One begins to understand why the statistician who can move his endpoints enjoys such an extraordinary advantage.

Your reduction to a universal local problem is very good mathematics. Your separation of the universal constant from the density-dependent integral is even better.

I would like to see substantially more of this object.

What does an optimal partition of a long Brownian path look like? Is there a satisfactory infinite-volume construction? What is the law of the interval containing the origin? How far must one inspect the path before one knows with reasonable certainty what happens near the origin?

And can we obtain respectable rigorous numerical bounds on the constant?

I should like to retire knowing its first two decimal places.

*Here there is a small drawing of a Brownian path, several rectangles, and what appears to be a very angry question mark.*

## III. The discovery you appear to regard as a side project

I turn now to the number of occupied bins.

I have some difficulty understanding why this material was initially presented to me as a supplementary investigation.

Every undergraduate is taught that the appropriate number of histogram bins is of order \(n^{1/3}\). Every sufficiently advanced undergraduate learns enough qualifications to make this statement defensible.

Your oracle, meanwhile, uses

\[
\boxed{
m\sim \kappa n^{2/3}
\int (f|f'|)^{1/3}\,dx
}
\]

under the appropriate regularity and tail conditions, with your present experiments suggesting \(\kappa\) in the neighbourhood of \(0.52\).

Twice the exponent!

And yet the risk remains of order \(n^{-2/3}\).

This is precisely the sort of apparent contradiction from which worthwhile statistical theory emerges.

The classical argument assigns a variance charge to a bin. Your oracle has discovered that one can arrange a great many bins whose empirical masses happen to agree remarkably well with their lengths and local densities. The usual accounting of one unit of statistical expense per rectangle becomes quite misleading.

There are two scales in this problem. The scale at which one obtains a good approximation to the density, and the much finer scale at which one can exploit the particular realization of the empirical process.

You must teach the reader to see both.

**I would make this separation of scales the organizing idea of the entire project.**

## IV. On the little bins

Now we come to my favourite result.

I refer, of course, to

\[
p_k=\frac{e^{-k}k^{k-1}}{k!},
\qquad k=1,2,\ldots
\]

The Borel distribution!

I nearly spilt my coffee.

You begin with a problem in density estimation, permit some intervals to slide about, and find the total progeny of a critical Poisson branching process sitting inside the histogram.

Do you appreciate how delightful this is?

In particular, the limiting proportions of occupied bins are approximately

| Observations in the bin | Proportion of bins |
|---:|---:|
| 1 | 36.79% |
| 2 | 13.53% |
| 3 | 7.47% |
| 4 | 4.88% |
| 5 | 3.51% |

More than half the occupied bins contain at most two observations.

And the limiting distribution has infinite mean.

This last fact is essential to the story. The average number of observations per occupied bin grows like \(n^{1/3}\), while the contents of a uniformly selected occupied bin converge to a perfectly respectable finite random variable.

There is no contradiction. There is a failure of uniform integrability, and somewhere among your rectangles a population of comparatively large bins carries a disproportionate part of the sample.

**Find out what these large bins are doing.**

You have told me the law seen by a man who selects a rectangle uniformly. I now wish to know the law seen by a man who selects an observation uniformly, and by a third man who selects a location according to Lebesgue measure on a bounded support.

I predict that these three gentlemen will return from the same histogram with quite different accounts of what they have seen.

This would make a very good paper.

## V. Certain heresies

*At this point the ink changes to red.*

### First heresy — The worship of the exact optimizer

Your treatment of nonattainment, limiting partitions, and the distinction between \(m^-\) and \(m^+\) is admirably conscientious.

Nevertheless, I forbid you to use the phrase *the number of bins required to attain the oracle risk* as a synonym for the number of bins used by an exact oracle.

Your own tolerance results demonstrate the danger.

For the linear density, the relevant threshold for preserving the order of the minimum occupied count is

\[
\tau\asymp n^{-7/3}.
\]

The risk itself is of order \(n^{-2/3}\).

Consider the extraordinary distance between these two quantities.

A statistician may surrender an asymptotically negligible amount of risk and dispense with an enormous number of rectangles.

Indeed, your intermediate regime

\[
m^-(\tau)\asymp (n/\tau)^{1/5}
\]

is among the most interesting results in the entire collection.

You have begun to describe the price of simplicity.

Finish the job.

I want a theory in which the number of bins is a resource, the excess loss is a cost, and the entire trade-off is visible. I want to know what becomes of this theory for a general smooth density, what constants arise, and what happens at the transition scales.

An oracle that insists on the very last improvement in the seventeenth decimal place is a fascinating mathematical creature. It is also a most unsuitable employee.

### Second heresy — Mistaking a good histogram for a good imitation of the oracle

Your pilot construction is clever. I particularly approve of the elementary inequality

\[
\sqrt{L(H_g)}
\leq
\sqrt{L_*}+2\|g-f\|_2.
\]

There is a considerable amount of statistical wisdom in this small inequality.

You have shown that, with sufficient smoothness, an entirely data-based procedure can inherit the oracle's leading risk constant.

Excellent.

But your subsequent work demonstrates that the following are separate accomplishments.

1. Obtaining the oracle's risk.
2. Obtaining its number of occupied bins.
3. Obtaining its distribution of bin contents.

The distinction is especially vivid in your results on grid resolution. A grid somewhat finer than \(n^{1/3}\) cells per unit length can suffice for first-order risk, whereas recovering the oracle count in the linear example demands at least order \(n^2\) cells.

This is a remarkable disparity.

You must resist the temptation to regard the more expensive achievement as automatically the more desirable one.

For a practitioner, I should quite possibly prefer the cheaper histogram.

### Third heresy — The innocent-looking tails

I see that the Cauchy distribution has been causing trouble.

Good.

The Cauchy distribution has rendered a century of distinguished service by exposing the concealed assumptions of statisticians.

Your examples with tails proportional to

\[
\frac{1}{x\log^p x}
\]

are particularly instructive.

| Tail parameter | Expected occupied count |
|---|---:|
| \(p>3/2\) | \(\asymp n^{2/3}\) |
| \(p=3/2\) | \(\asymp n^{2/3}\log n\) |
| \(1<p<3/2\) | \(\asymp n^{1/p}\) |

And then the iterated logarithms, and ultimately the absence of any universal sublinear rate, despite the fact that each individual \(H^1(\mathbb R)\) density has sublinear expected count.

Very fine.

I approve especially of the smooth counterexamples. One can dismiss a pathological density with too many discontinuities. It is considerably more difficult to dismiss a smooth, symmetric, decreasing density that has merely declined to possess a convenient moment.

However, I want the staircase examples kept in plain view. The finiteness of

\[
I(f)=\int(f|f'|)^{1/3}
\]

is so seductive a candidate for a complete characterization that a reader will believe it is sufficient approximately three pages before you inform him otherwise.

Tell him sooner.

### Fourth heresy — Excessive confidence in numerical constants

I have seen your earlier estimate of \(\kappa\) near \(0.6\), your subsequent estimate near \(0.52\), and the difficulties with finite-size extrapolation.

I have also seen the estimate

\[
v\approx 0.375
\]

for the universal variance constant.

*Three eighths?*

*Is it?*

*Prove it.*

Until then, please keep the decimal point.

*The words “THREE EIGHTHS?” have been written a second time in the margin and subsequently crossed out.*

## VI. On the fluctuations

The possibility that

\[
\operatorname{Var}(m)\sim vn
\]

with a universal \(v\), independent of the density under suitable nonflatness and regularity assumptions, strikes me as almost as surprising as the Borel law.

The density enters the leading mean through a rather particular integral and then, in the appropriate class, disappears from the leading variance.

I should like a more intuitive explanation of this cancellation.

I am pleased that you have been careful to center your central limit theorem at \(\mathbb E m\).

Do not allow some overenthusiastic person to replace this by the first-order asymptotic expression for the mean without establishing an adequate remainder estimate.

That person may very well be one of you.

The extension to the full compact \(H^1\) setting with derivative nonzero almost everywhere, without the additional quantitative regularity assumptions, is a worthy open problem. The behaviour near nearly flat regions deserves particular attention.

There is a small industry to be established here.

## VII. On the mechanical verification of mathematics

I have examined your Lean development.

Initially I regarded this enterprise with considerable suspicion. I have since been obliged to revise my opinion.

The unrestricted knots, the sample-dependent partitions, the possible absence of minimizers, and the simultaneous bounds over competing partitions furnish precisely the sort of circumstances in which a human being can write “clearly” and thereby conceal six months of difficulty.

Your formal work on the linear density, the compact \(H^1\) count bounds, the Borel law in the linear case and the heavy-tail constructions is impressive.

I particularly admire the decision to formalize the counterexamples.

However, there are limits.

A formally verified order bound is an order bound. The sharp constant constitutes a further theorem. A formally verified pilot estimate does not, by itself, establish the Brownian oracle limit upon which its statistical interpretation depends.

And a manuscript read by several computational assistants has undergone a useful internal audit. The journal will still wish to appoint its own referee, who may be considerably less cooperative.

Maintain your ledger of precisely what has been established, under which hypotheses, and by which means.

This is excellent scientific housekeeping.

## VIII. What I should like you to do next

*The following portion is written on a fresh sheet, headed “Arbeitsprogramm” and underlined twice.*

I propose the following programme, in approximately this order.

### 1. Establish the geometry of a typical oracle histogram

Give me the joint behaviour of bin length, bin occupancy, local slope, empirical discrepancy and neighbouring bins.

Explain how the microscopic Borel population and the larger intervals responsible for the statistical approximation coexist.

Find the appropriate scaling limits, including those obtained by sampling a bin, an observation and a location.

This is my first choice for a new mathematical investigation.

### 2. Develop the complete loss–complexity trade-off

Study

\[
R_n(M)=
\mathbb E\inf_{\mathcal P:\,m(\mathcal P)\le M}
\|H_{\mathcal P}-f\|_2^2.
\]

What happens when \(M\) is comparable to \(n^{1/3}\)? When it lies strictly between \(n^{1/3}\) and \(n^{2/3}\)? When it approaches the natural count of the unrestricted oracle?

What is the smallest computational and representational expenditure with which one can obtain, say, 99 per cent of the available improvement?

Your tolerance calculations are an excellent beginning.

This is my first choice for a new statistical investigation.

### 3. Produce a histogram that an ordinary statistician can use

I want a procedure with a defensible pilot, sensible treatment of boundaries and tails, a computational cost that does not require a special appropriation from the Ministry, and a satisfactory finite-sample investigation.

Compare it with serious competitors.

Show me the actual histograms, including the embarrassing ones.

I am particularly interested in whether a deliberately simplified near-optimal histogram might be more useful, more stable, and more intelligible than its exact counterpart.

### 4. Return to the universal constants

Determine \(\kappa\), \(v\), and the Brownian risk constant as accurately and rigorously as possible.

Investigate whether they admit representations in terms of excursions, contact processes, renewal quantities or other familiar probabilistic objects.

There is an unusual amount of universal structure here. I doubt very much that you have reached the bottom of it.

### 5. Only then venture into higher dimensions

I know perfectly well that somebody has already suggested rectangles in the plane.

Please ask him to sit down.

First establish which features of your one-dimensional theory depend essentially on ordering, which depend on the empirical-mass constraint, and which arise from local Brownian scaling.

The distinction between arbitrary rectangular partitions, recursive partitions and product grids will be substantial. There are sufficiently many difficulties in one dimension to occupy us until Christmas.

I decline to specify the year.

## IX. On publication

You have enough material for several papers, and I fear you may be attempting to write all of them simultaneously.

I would favour the following division.

| Paper | Principal subject |
|---|---|
| I | The gain from choosing histogram bins after sampling, the Brownian constant and attainable risk |
| II | The \(n^{2/3}\) count law, the universal constant and the Borel distribution |
| III | Heavy tails, exceptional densities and the complete range of growth rates |
| IV | Universal fluctuations and the local probabilistic structure |
| V | Approximate optimization, complexity and practical construction |

The regular-grid results make a particularly effective companion to the first paper.

Do not bury the Borel distribution in a supplement. I shall regard this as a personal affront.

## X. My verdict

When I was a younger man, I believed that the elementary theory of histograms had been essentially completed.

I now believe that we had completed the elementary theory of histograms whose intervals were chosen in a sufficiently unimaginative fashion.

Your work reveals a considerable mathematical difference between choosing a partition in anticipation of a random sample and choosing a partition in response to its realized fluctuations.

The gain in risk is striking.

The proliferation of bins is stranger still.

The appearance of critical branching probabilities is, to my mind, the indication that there is a much deeper probabilistic mechanism at work.

Follow that mechanism.

And please remember that the most interesting question is gradually changing. You began by asking how well a histogram can estimate a density. You are now in a position to ask what a histogram becomes when it is permitted to exploit all the information in the empirical process, subject to the ancient and honourable obligation that every rectangle must contain exactly the mass it has been given.

That is a very good problem indeed.

I am proud of you.

With warm regards, and with considerably fewer reservations than I had in February,

*Ihr ergebener*

**Prof. Dr. Dr. h.c. Heinrich Histogram**  
*Ordinarius für Mathematische Statistik*

---

**P.S.** The uniform density is a wonderful example. One occupied bin suffices, while the maximum count among limiting optimal fits exhibits the birthday phenomenon. Put this near the beginning of a lecture. It will confuse the audience in exactly the right way.

**P.P.S.** I enclose my calculations concerning the constant \(3/8\). They are incorrect. Perhaps you can establish at which line.

**P.P.P.S.** Whoever discovered the Borel law is invited to dinner.