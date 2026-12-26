# Whole-line benchmark

The ten Berlinet–Devroye targets are exactly the rows of
[the local registry extract](../whole/benchmarks.csv) with set bd,
entire_line TRUE and L2 TRUE. Numbering follows
[Mildenberger and Weinert (2012)](https://doi.org/10.18637/jss.v046.i14).
The generators, CDFs and squared norms in laws.R do not require the registry.
check.R cross-checks them against the original semigroup-kde R source
(path override as its first argument), quadrature and uniform transforms.

Run at oracle project root in PowerShell with Rtools45 and R 4.5.2 on PATH.
Use KernSmooth and histogram 0.0-25 or the archived R files described in
[the earlier comparison](../whole/README.md). The compiled shortest path
library uses the same recurrence as the base R code.

    g++ -O3 -static -shared sim/whole/paths.cpp -o "$env:TEMP/whole_paths.dll"
    Rscript sim/bd/check.R
    Rscript sim/bd/small.R "$env:TEMP/whole_paths.dll"
    Rscript sim/bd/report.R --small
    Rscript sim/bd/small-check.R
    Rscript sim/bd/study.R "$env:TEMP/whole_paths.dll"
    Rscript sim/bd/report.R
    Rscript sim/bd/comb.R "$env:TEMP/whole_paths.dll"
    Rscript sim/bd/uncertainty.R

## Main paper

The sample sizes are 20, 50, 100, 250 and 1000. Each of the 50 settings
uses 1000 independent replicates. The seed is 20000000 + 2000000 *
density ID + 1000 * n + replicate. The script small.R calls the same
bd_trial function as the earlier experiment. It writes batches of 50
trials to ../.lake/bd-small and combines them in small-runs.csv. The
--small flag on report.R produces small-summary.csv and small-relative.png.
The paper uses note/small-findings.tex for its prose interpretation.

The script small-check.R recomputes the RMG estimates at the maximum
and nearest-median RMG loss per setting using the full combined selector.
It records the bin with the largest integrated squared height in each fit
in small-audit.csv. No observations or fits are removed.

## Supplement

The earlier experiment uses 256, 4096 and 65536 observations, with 100
replicates per setting. Its seed is 12500000 + 100000 * density ID +
1000 * log2(n) + replicate.
Rerunning study.R writes 600 five-replicate batches to ../.lake/bd and the
combined runs.csv here. The order of the data in runs.csv does not affect
the estimates. report.R produces summary.csv and relative.png. The interpretation is in
note/findings.tex. The post hoc smooth comb comparison in comb.R uses
the same seeds and halves the bandwidth on the same observations.

With both runs files and cv-runs.csv.gz available, uncertainty.R creates the supplementary
tables and the two uncertainty CSVs. It resamples paired losses within
each setting 1000 times, retaining the ten fixed densities. The standard
errors of the median ratios are descriptive and cannot capture extremes
absent from the samples. The win percentages pool all 10000 samples at
each main sample size and count strict wins for the projection. Compile
histograms.tex and supplement.tex separately in note. Check both prose
files against updated runs if the design changes.

## Cross-validated pilot

This is the pilot of the paper and the supplement. The column SJ in the first
runs, and what report.R, comb.R and bin-counts.R make of it, belong to an
earlier version with the bandwidth of Sheather and Jones. They are kept as a
record and to check the reruns. No table or figure of the paper uses them.

cv.R refits the projection with the cross-validated bandwidth of the paper's
Theorem 2 (grid 2^(-j/4) in [1/n,1], fixed before any result was seen) on the
samples of both experiments. It needs neither KernSmooth nor histogram.
It recomputes the oracle and Sheather-Jones losses. They agree with the
stored runs to 1e-12, except one Sheather-Jones loss (Cauchy, n=1000,
replicate 217) that differs by 1e-6. There the bandwidth differs in the last
digit between R versions and two paths nearly tie.

    g++ -O3 -march=native -ffast-math -shared -fPIC sim/bd/cv.cpp -o cv.so
    Rscript sim/bd/cv.R paths.so cv.so 20,50,100,250 1 1000
    Rscript sim/bd/cv.R paths.so cv.so 1000 1 1000
    Rscript sim/bd/cv.R paths.so cv.so 256,4096,65536 1 100
    Rscript sim/bd/cv-report.R --final

On Linux delete __declspec(dllexport) from paths.cpp before compiling it.
The replicate ranges can be split over several processes. The last command
writes cv-runs.csv.gz, cv-summary.csv, note/cv-table.tex and
note/cv-density.tex. CV2 uses powers of two only. Without the output of cv.R
it starts from cv-runs.csv.gz. uncertainty.R and

    Rscript sim/bd/bin-report.R paths.so cv.so

then make the other tables, the bin counts and Figure 1 of the paper.

## Shared conventions

MISE is the arithmetic mean of whole-line integrated squared error using
analytical bin masses, including the fixed exterior bins. SJ is the
projected count histogram with the Gaussian pilot bandwidth returned by
stats::bw.SJ(x) on the full sample in R 4.5.2. There is no trimming,
clipping, replacement bandwidth or change to the default bin count.
It uses the exact same grid and exterior as the infeasible sample oracle.
No standardization or data recentering. The benchmark retains the previously
selected formula and includes the difficult off-center Marronite mixture.
A part of its mass at -20 is outside the pilot core at every tested n.
The other methods choose their own grids. FD and Wand use origin zero,
BR and RMG the sample range. RMG uses the archived package's irregular
fit and the fast regular BR likelihood comparison in compare.R. The
regular cap is 1000. On extreme ranges, normalized data can lose precision.
The main risk comparison concerns these implementations, not hypothetical
optimal tunings. Record the default Wand grid warnings rather than
silently dropping samples. A single Pareto observation exceeded exact
cell indexing at n=65536, replicate 19. The evaluation-only code in
eval_grid keeps the observation's singleton contribution, bounding the
omitted cross term below 1e-25. This does not change the public estimator,
which rejects indices it cannot safely represent.

In both summary files ratio is method MISE over projection MISE, with a paired
delta-method SE. Delta is method minus projection, with its paired SE.
The figure instead puts the projection in the numerator in both panels.
The best competitor is determined by the lowest estimated MISE in a
setting, never separately per sample. There is no correction for selecting
the minimum. The paper takes the median across the ten density-specific
ratios for each comparator separately.
