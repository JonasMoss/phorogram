# Do $x$ and $x^2$ make the cosine slope safe? A test on 16 new densities

*By an AI agent. The rules, laws and cutoffs were [frozen](SPEC.md) before the samples were drawn. All numbers are in
[results.md](results.md), the losses of every draw in `draws.csv.gz`.*

## Decision

**No. Both candidates fail, by a wide margin.** $R$ is the mean loss over that of the spline histogram with the same budget,
$B=\lfloor n^{1/3}\rfloor$, 500 draws. To pass, a rule needs median at most 1.10, 14 of 16 laws with $R\le1.25$ and no $R>1.50$.

| Slope | Median $R$, $n=500$ / $2000$ | Laws with $R\le1.25$ | Largest $R$ | |
|---|---|---|---|---|
| Cosine $+x+x^2$ | 0.96 / 1.01 | 11 / 11 | 6.37 / 8.19, kurtotic | fails |
| Mean of string and cosine $+x+x^2$ | 0.98 / 1.02 | 12 / 12 | 5.87 / 3.46, kurtotic | fails |

The success on the first twelve laws did not carry over. Those laws have no narrow peaks.

**The extra terms do what they should.** They reduce the mean loss of the cosine rule by 33% ($n=500$) and 35% ($n=2000$) on the
laws that are steep at an end, and by 2% and 16% on the others. They cannot help where the trouble is in the interior.

## Exploratory: more cosines

*Found after the results, so it is not part of the decision.* The series has at most $n^{1/3}$ cosines, that is 7 and 12. A peak
of width 0.02 needs more. At $n=2000$ cross-validation took all it was allowed in every draw on laws 2, 3, 6 and 13, and these
are the four laws where the cosine rule fails. [cap.cpp](cap.cpp) allows $cn^{1/3}$ cosines, all laws in [cap.txt](cap.txt):

| Cosine $+x+x^2$, at most | Median $R$, $n=500$ / $2000$ | Laws with $R\le1.25$ | Largest $R$ |
|---|---|---|---|
| $n^{1/3}$ terms | 0.96 / 1.01 | 11 / 11 | 6.37 / 8.19 |
| $2n^{1/3}$ | 0.99 / 1.00 | 13 / 15 | 2.82 / 1.38 |
| $4n^{1/3}$ | 0.97 / 0.98 | **16 / 16** | **1.17 / 1.19** |
| $6n^{1/3}$ | 0.99 / 0.98 | 16 / 16 | 1.17 / 1.19 |
| $4n^{1/3}$, the 12 laws of the first benchmark | 0.93 / 0.91 | 12 / 12 | 1.04 / 0.99 |

* **The last row was not used to find the change.** Factor 4 and the criteria were fixed before it was computed. But the terms $x$ and $x^2$ were
  chosen on these samples, so it is not a clean test either. The clean one is the [third benchmark](../budget3/README.md), which the rule with $4n^{1/3}$ terms passes.
* **The price** where few terms are enough is up to 12% ($n=500$, law 11 of the first benchmark).
* **The mean with the string slope does not profit as much.** With $4n^{1/3}$ terms it still has $R=1.62$ and $1.58$ on laws 3 and 6. The string
  averages over neighbouring pieces and is itself bad on narrow peaks ($R$ up to 5.93).
* With this change the plain cosine rule needs no string at all. It is a pilot rule: a series in place of a spline.

**Theory.** With $x$, $x^2$ and at most $cn^{1/3}$ cosines the slope is consistent for every $f\in H^1$ and every $c>0$, so the rule attains the
budget curve in the limit. [Note](../../notes/slope-series.md), with a Lean proof. The theorem does not say which $c$ to use.

## Run

`OUT=/path/to/scratch ./run.sh`, about half a minute on 4 cores. For cap.txt then `NEW=... OLD=... ./cap.sh`, where OLD has the samples of
[the first benchmark](../budget/README.md#run).
