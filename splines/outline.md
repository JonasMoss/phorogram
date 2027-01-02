# Outline: how many knots does a spline need, and where?

*Draft outline by an AI agent, 2 January 2027. No human has read it, and only the proofs in [knots](knots.md) and [hindsight](hindsight.md) have been refereed, by other agents.
It proposes what should replace the plan in the [README](README.md). Evidence is in [explore](explore/README.md).*

## The chapter in short

**Question.** When is it worth placing knots unevenly, how many are needed, and what does it help to see the data first?

**Answer.**

1. **Uneven knots matter when $f$ is not smooth.** For a smooth density they often save 5 to 30 percent. At a pole, a jump, a kink or
   a fractional zero they usually improve the *rate*.
2. **Few knots are enough.** The best number has order $n^{1/(2s+1)}$. Seeing the data first raises it by about a quarter for continuous lines.
3. **Hindsight gains only a constant factor**, and less for smoother pieces: about 3.7 for histograms and 1.5 for continuous lines.
4. **Learning the knots from the sample pays only in case 1.** For a smooth density, a pilot good enough to match hindsight is already better than the spline.

**Main example.** Continuous lines, $s=2$. Broken lines (jumps allowed at the knots) come second, because there the best knots can be computed exactly and
the histogram proofs are closest. Quadratics only show the trend. The histogram is $s=1$ throughout.

**Format.** One entry in the style of the [histogram entries](https://github.com/JonasMoss/phorogram/tree/main/oracle/entries), and one page in the
[survey](https://github.com/JonasMoss/phorogram/blob/main/oracle/survey.md). No separate paper.

## 1 to 3. One formula, equal against free knots, how many and where

**Written:** [How many knots, and where, before seeing the data](knots.md). Two things changed from the first outline:

* Poles, jumps, kinks and fractional zeros are one theorem with one number $a$.
* A kink does not cost continuous lines the rate if the number of equal knots is the best one, because a knot then falls close enough to the kink. The same holds for a jump and a histogram. A typical number of knots does lose the rate.

## 4. Choosing the knots after seeing the data

**Written:** [Choosing the knots after seeing the data](hindsight.md). What the first outline listed as missing is now there: the limit of the loss for samples, for separate pieces of any degree and for continuous lines.
Whether a finite number of knots per natural length reaches the limit exactly is still a **Conjecture**.

## 5. Learning the knots from the sample

*Purpose: say honestly when it is worth doing.*

* **Smooth density: circular.** Matching hindsight takes a pilot with loss of smaller order than the spline's. Then one should use the pilot. Even a pilot that only estimates $f^{(s)}$ consistently can be turned into
  something better than every spline of order $s$. The exception is when few knots are wanted for their own sake.
* **Kinks, jumps, poles: not circular.** Pilots with equal knots lose the rate too, unless a knot happens to fall on the singular point. So a rule must adapt to the place.
* **Candidate rule.** The pruned tree for histograms, with a line in each leaf. The loss still adds over leaves. Gluing the lines comes afterwards.
* **Price per knot if the knots are fitted.** For broken pieces the histogram argument suggests a jump in the loss by a factor $2s+1$ at the critical price. For continuous lines the guess is a factor 9.
* **The old rule as a negative result.** In the archived study its uneven knots beat equal knots of the same number in 22 of 96 settings. Its pilot has 2 to 4 base cells and cannot see where the knots belong.

| | |
|:--|:--|
| Status | Circularity **Paper**, a short argument, not refereed. Prices **Conjecture**. Study **Simulation** |
| Borrow | The sample used twice ([attainment](https://github.com/JonasMoss/phorogram/blob/main/oracle/entries/attainment.md)), and the pruned tree from the entry on rough densities |
| Missing | The rule, its rate at poles and kinks, and one fresh paired study with such densities |

## 6. Open questions and earlier work

* **Open:** the number of knots at the exact optimum, the hindsight limit for smooth splines of degree two or more, the critical price per knot, and a rule with the free-knot rate at every pole.
* **Earlier work:** Burchard and Hale (1975), Barrow and Smith (1978) and Pence (1987) for approximation. Agarwal and Studden (1980) for regression. Huang and Studden (1990) for densities.
  Shen, Han and Han (2020) for the minimax price of free knots. Sart (2021) for rates over classes with poles.
* A short search found no hindsight oracle for splines. That does not show that there is none.

## What to leave out

| Material | Where it goes |
|:--|:--|
| Histogram notes in `notes/` (`optimal-placement`, `histogram-pilot`, `irregular-knots`, `regular-oracle`, `uniform-sampling`) | Replaced by the histogram entries. Link to those |
| `quarter-*`, `fancy-*`, `second-order`: tuning of histogram rules | Stay as they are, not in the chapter |
| Phorograms, fractional orders, endpoint powers, unbounded support, penalized adaptation | Side topics, one line with links |
| The plug-in theorem, which is proved three times | Keep `phorogram-plugin`, mention it once in section 5. Its rounding alone costs a factor of 1.46 for $3x^2$ at $n=10^5$ |
| The paper draft | Stop work on it. Take the opening example $3x^2$ from it |

## Order of work

1. Done: [sections 1 to 3](knots.md), with proofs. The survey page is to be cut from it.
2. Lean: the formula for general $s$, then Lemmas 2 and 3 of [the entry](knots.md#three-lemmas), which give the lower bounds.
3. Lean: the [explicit bound](hindsight.md#2-the-limit) for separate lines. It follows from the histogram bound by one inequality.
4. Done: [section 4](hindsight.md), with the limit for separate pieces and for continuous lines.
5. Try the finite number of knots for broken lines. Stop if the chain argument does not close.
6. Section 5: try the tree with lines on poles and kinks before proving anything.

## To decide

1. **Is the claim in section 5 acceptable as the chapter's message?** It says that learned knots are not worth it for smooth densities, which reverses the present README.
2. **Should steps 5 and 6 be done at all?** They are new research, and the project is meant to be consolidating.
