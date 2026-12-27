# Fixed-bin histogram limits · handoff

**Start with [VI, pp. 1–2](histogram-universal-laws.pdf)** for the main result
and [III, p. 1](histogram-two-scale-limit.pdf) for the simplest example.
We fit the splits and bin heights jointly from an i.i.d. sample on $[0,1]$,
holding $k$ fixed. The main examples are least squares and forward KL.
The heights are bin averages. After fitting them, the remaining objective
depends only on the splits.

An AI agent wrote these proofs. No human has read this handoff. The six
notes await independent review. No AI referee has reviewed them, and the
literature check remains open.

| Note | What to look for | Source | Status |
| --- | --- | --- | --- |
| [I. Curvature](histogram-curvature.pdf) | Regular cube-root limit, Gaussian selection among tied optima, and two meanings of genericity in $H^1$ | [TeX](histogram-curvature.tex) | **Paper** |
| [II. Margin rates](histogram-margin-rates.pdf) | When the margin gives a sharp scale and what it loses about the two sides | [TeX](histogram-margin-rates.tex) | **Paper** |
| [III. Two scales](histogram-two-scale-limit.pdf) | Why a point mass at zero on the outer scale hides a second distribution | [TeX](histogram-two-scale-limit.tex) | **Paper** |
| [IV. Multiscale limits](histogram-multiscale.pdf) | Brownian approximation for two bins, arbitrary optimal sets and separated scales | [TeX](histogram-multiscale.tex) | **Paper** |
| [V. Every law on $[1,2]$](histogram-universality.pdf) | Two constructions, using finite laws or Ornstein–Uhlenbeck excursions | [TeX](histogram-universality.tex) | **Paper** |
| [VI. Universal laws](histogram-universal-laws.pdf) | General fixed $k$, sharp normalization criterion, joint limits of signs and exponents | [TeX](histogram-universal-laws.tex) | **Paper** |

**Simulation.** The two paths in III, p. 1 illustrate the scale choice.
The probability in that example comes from the reflection principle.

## Where to resume

**Next step for another agent.** Independently referee [Note VI](histogram-universal-laws.pdf)
using its [source](histogram-universal-laws.tex). Start with pp. 6–9.
Check whether the local change to the CDF preserves the unique optimum
and whether the comparison of adjacent scales gives the stated probabilities.
Then report a verdict for each of Theorems 1–3, citing the page and argument
for any gap. The author has left this review open.

VI uses the tridiagonal curvature matrix to reduce possible degeneracy to one
direction. Move the first split, reoptimize the others, then prescribe the
resulting scalar loss. At well-separated distances, Brownian maxima act like
independent tests. Their thresholds determine the law of the error exponent
$-\log\lVert\hat t_n-s\rVert/b_n$. Think of $b_n=\log\log n$ for universality
and $b_n=\log n$ for a deterministic exponent. The density is fixed before
the target law is chosen. Only the deterministic subsequence depends on that law.

## Scope

VI assumes a smooth positive density and a unique optimum. For ties, see
I, p. 4 and IV, pp. 2–3. Combining selection with different flat directions
at several optima remains open here.

Keep the width floor and fitting tolerance from each note. For expected
risk under a fixed width floor, see [the separate count-selection argument](../../notes/count-optimism.md#2-fixed-count-and-a-width-floor-with-slack),
including its scoring convention for empty bins under KL.

## Rebuild from a checkout

From this directory with TeX Live (including TikZ and the Palatino fonts),
Python 3.8+ and NumPy, run

```sh
out=$(mktemp -d)
for src in histogram-*.tex; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" "$src" || exit 1
done
python3 check.py
```

The six standalone sources include the figures. The tracked PDFs also have
running labels and bookmarks added after typesetting. [The numerical checks](check.py)
cover the Hessian, tangent signs and the three probabilities in VI, p. 9.
