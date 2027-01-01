# Third check of the survey: the whole text after the style edit

*Written by an AI agent that did not write the survey. No human has read this.*

Question: is the current text of the [survey](../survey.md) right, from start to end? The wording was edited after the [first](survey-text.md) and [second](survey-text-2.md) check.

**Verdict.** No theorem is misstated and no number is wrong. Three sentences between the theorems claimed too much, one result had lost its mark, one sentence was unclear, and three credits were short or missing. All are corrected.

## Corrected

1. *Section 1.* "Squared error hardly counts a spike with few observations." This is false for narrow spikes, and section 5 says so: one observation in a bin of width $10^{-6}$ adds $1$ to $\int H^2$. It holds for a spike as wide as a bin, which is what the sentence before is about. The text now says "such a spike".
2. *Section 3.* "Changes of bin width have the same threshold" had lost its mark and its link to `oracle_gap_iff` in the style edit. Both are back.
3. *Section 4.* "All histograms have the same integral, so adding a constant to it": "it" read as the integral. Now "to the pilot".
4. *Section 5, earlier work.* The text gave the error $(\log n/n)^{1/3}$ of the string to the regression paper only. The density paper has it too (Davies and Kovac 2004, Theorem 4.2 (d)).
5. *Section 5, earlier work.* The limit $GJ$ for the Grenander estimator was not credited. It is in Kulikov and Lopuhaä (2005) and Durot (2007), in probability, for smooth strictly monotone densities.
6. *Section 6, Theorem 6.3.* The one third in the idea is a known identity for one cut (Groeneboom 2011, Lemma 2.4). Credit added.
7. *Section 7, grids.* A coarse grid "is mostly used up". `grid_order` gives the order only, so a fixed share, not most.
8. *Section 8, weak trends.* "Less than one natural length, as in Theorem 4.4". The theorem needs $\sqrt n\,b_n\to0$, so the interval is a vanishing part of a natural length.

## Compared with Lean

Every sentence marked **Lean** was compared with the statement that it links to: hypotheses, constants, kind of convergence and quantifiers. This covers Theorems 1.1 to 8.5 and the marked sentences between them. They agree, apart from points 2 and 7. Nothing was built, and the proofs were not read.

## Numbers

Recomputed, and right:

* *Sections 1 to 3.* Natural lengths ($0.08$ to $0.11$, and 10, 22, 102 in all), $J=0.990$, $C_{\rm fix}$, the table for equal bins, widths $0.14$ and $0.21$, $0.8175$, $1.89$ and $1.37$, $3.75$ and $7.3$, the limits 4 and 19, $0.0022$ and $0.0082$.
* *Sections 4 and 5.* The factor of about two at $n=10^6$, $b^2/12$ and $b^2/60$, the spike, $7.7$ for $k=100$, the factor three, $\log\log100=1.53$, $G=0.6641$, $0.81$ and $2.04$.
* *Sections 6 to 8.* $0.52$, $\frac1{48}$, $m=0.418$, $0.0042$, $0.0167$, $0.0019$, the factor nine, $51\pm4$ and $5150\pm400$, the Borel shares, $612$, $39.6$, the exponents for grids, $1.04$, the birthday law.

Simulated values were compared with the entries, not simulated again. The captions were compared with the entries, and with the code and data of the pictures.

## Credits

Each was compared with [the sources](../notes/survey-sources.md), not with the papers. They agree, apart from points 4 to 6.
