# Fixed-bin histogram limits · handoff

**Start with [VI, pp. 1–2](histogram-universal-laws.pdf)** for the main result
and [III, p. 1](histogram-two-scale-limit.pdf) for the simplest example.
We fit the splits and bin heights jointly from an i.i.d. sample on $[0,1]$,
holding $k$ fixed. The main examples are least squares and forward KL.
The heights are bin averages. After fitting them, the remaining objective
depends only on the splits.

**Paper.** These are AI-written proofs. No human has read this handoff.
There has been no independent AI referee report, human sign-off or Lean
verification of these arguments. The literature check is open.

| Note | What to look for | Source |
| --- | --- | --- |
| [I. Curvature](histogram-curvature.pdf) | Regular cube-root limit, Gaussian selection among tied optima, and two meanings of genericity in $H^1$ | [TeX](histogram-curvature.tex) |
| [II. Margin rates](histogram-margin-rates.pdf) | When the margin gives a sharp scale and what it loses about the two sides | [TeX](histogram-margin-rates.tex) |
| [III. Two scales](histogram-two-scale-limit.pdf) | Why a point mass at zero on the outer scale hides a second distribution | [TeX](histogram-two-scale-limit.tex) |
| [IV. Multiscale limits](histogram-multiscale.pdf) | Brownian approximation for two bins, arbitrary optimal sets and separated scales | [TeX](histogram-multiscale.tex) |
| [V. Every law on $[1,2]$](histogram-universality.pdf) | Two constructions, using finite laws or Ornstein–Uhlenbeck excursions | [TeX](histogram-universality.tex) |
| [VI. Universal laws](histogram-universal-laws.pdf) | General fixed $k$, sharp normalization criterion, joint limits of signs and exponents | [TeX](histogram-universal-laws.tex) |

## Where to resume

VI uses the tridiagonal curvature matrix to reduce possible degeneracy to one
direction. Move the first split, reoptimize the others, then prescribe the
resulting scalar loss. At well-separated distances, Brownian maxima act like
independent tests. Their thresholds determine the law of the error exponent
$-\log\lVert\hat t_n-s\rVert/b_n$. Think of $b_n=\log\log n$ for universality
and $b_n=\log n$ for a deterministic exponent. The density is fixed before
the target law is chosen. Only the deterministic subsequence depends on that law.

1. Check VI, pp. 6–9 first, especially the local change to the CDF and the
   comparison between adjacent scales. VI develops the finite-law argument
   from V and can be read on its own.
2. VI assumes a smooth positive density and a unique optimum. For ties,
   start at I, p. 4 and IV, pp. 2–3. Combining selection with different flat
   directions at several optima remains open here.
3. Keep the width floor and score tolerance from each note. For the link to
   [count selection](../../notes/count-optimism.md), expected risk still
   needs tail bounds, especially for empty bins under KL.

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
