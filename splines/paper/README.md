# How many knots, and where?

[Read the draft](main.pdf) · [LaTeX entry point](main.tex) · [References](references.bib)

This is an authorless working draft. The main text is in [article.tex](article.tex)
and [study.tex](study.tex). The mathematical appendices are in
[theory.tex](theory.tex) and [learning.tex](learning.tex). Numerical
details are in [details.tex](details.tex).

## Rebuild

Run the following from the directory containing both `paper/` and `sim/`.
The TeX source includes the generated tables and vector figures. To
compile the paper alone, the last command is sufficient. Tectonic needs
its TeX bundle or access to fetch missing files.

~~~sh
Rscript --vanilla paper/block-study.R
Rscript --vanilla paper/exhibits.R
tectonic paper/main.tex
~~~

Alternatively run XeLaTeX, BibTeX and XeLaTeX twice more on `main` from
inside `paper/`. No shell escape is required.

- [block-study.R](block-study.R) uses base R and `sim/spline_knots.R`.
  It regenerates [block-draws.csv](block-draws.csv). The three loss columns
  are divided by the theoretical leading risk. There are 400 independent
  samples per size, shared by both families and all designs. The population
  grid uses exact quantiles of the limiting intensity and a rounded count.
  Its finite-sample risk is a comparator, not a lower bound.
- [exhibits.R](exhibits.R) reads the block CSV and
  `sim/jh/sliding_runs.csv` to regenerate the numerical tables and both
  figures. The catalogue file contains 19,200 paired samples. Its loss
  columns are unscaled ISE. This step needs no external research checkout.
- The full project also has `sim/spline_run.R` and `sim/spline_time.R`.
  Regenerating the historical catalogue from scratch requires additional
  inputs including `sim/jh/gain_runs.csv` and the Jones–Henderson
  generator from the external research checkout. See the project's
  spline-study.md for the original workflow. The portable archive
  contains the saved catalogue losses and fitting code, not that checkout.

## Editorial checks still open

The proofs are draft mathematical arguments. Independently check the
Bernoulli endpoint repairs, the compact transfer, and the full-sample
concentration and projection arguments. Keep priority claims narrow. The
[1990 report](https://web.archive.org/web/20241211125959id_/https://www.stat.purdue.edu/docs/research/tech-reports/1990/tr90-52.pdf#page=11)
attributes the polynomial-spline knot density to the dissertation.
The [1993 article](https://doi.org/10.1080/03610929308831214) gives the
integrated risk terms for equal spacing. See [the source comparison](prior-art.md)
for page references. [Kogure (1987)](https://www.jstor.org/stable/2241813)
gives the histogram oracle in Theorem 1, locally equal cells in
Proposition 2 and the local count calculation on p. 1028.
The catalogue study is exploratory. Before submission, freeze the
methods and test on new targets. Confirm author names and affiliations.
