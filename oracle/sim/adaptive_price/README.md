# Global tree fitting and CART on paired samples

[Paper](../../note/adaptive-trees.pdf) and [LaTeX](../../note/adaptive-trees.tex). Run from this directory with g++ and Python 3.9 or later.

~~~sh
sh run.sh > paired.dat
sh sample-run.sh > samples.dat
sh nofloor-run.sh > nofloor.dat
python3 check.py
~~~

The first two columns are the two available left fractions. Within a setting all prices and both rules use exactly the same path or sample. Separate settings use independent seeds. SE columns give Monte Carlo standard errors of the preceding means. Costs in the first two files use CART minus global for the paired difference. The global objective dominates on every path, which the programs check. This does not order the true losses.

* **paired.dat** uses one Brownian motion on a root of length L. The floor is a minimum child width in Brownian units. The root noise is integrated out. The cost, score advantage of the global fit, and leaf counts are per unit length. The complete endpoint grid includes all feasible cuts of all competing trees. The recursion uses correlated contrasts from that grid. It checks the endpoints to floating point precision. The finite roots need not yet have the limiting risk.
* **samples.dat** uses exact conditional binomial draws for the count vector under f(x) = 1/2 + x. The floor column is the physical minimum width multiplied by the cube root of n. Fits maximize twice log likelihood minus price times leaf count. Costs are integrated squared errors multiplied by n to the power 2/3 and divided by J. The projection bias on a leaf of length h is h cubed divided by 12. Comparisons use a small tolerance for numerical ties, choosing the earlier fraction or stopping on a tie.
* **nofloor.dat** pairs each unconstrained fit with its fit at physical width n to the power -2/3. The paired difference is unconstrained minus constrained. The programs generate individual observations by inverse CDF. The lowest tested price, 6, exceeds four times the log reciprocal of the shortest fraction in either menu. Every node with at most two points can therefore be stopped exactly on either tree. There is no depth cap. The asserted finite expectation does not guarantee finite variance, so the reported empirical standard errors here are descriptive.
* **check.py** checks row counts, finite values, signs of score differences, arithmetic of the paired differences and monotonicity of the selected sizes. It also invokes the executable from run.sh to compare duplicate cuts against one another and to check a root on which no cut is legal.

The experiments use the standard library random distributions from the workspace g++ installation. Other standard libraries can give different streams at the same seed. Build the paper from oracle/note with latexmk -pdf adaptive-trees.tex.
