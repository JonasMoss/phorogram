# Constant for likelihood pruning at one prescribed fraction

The proof is in [priced-trees.tex](../../note/priced-trees.tex). Run in this directory with a C++17 compiler. The text files record runs with g++ and libstdc++. All prices are on the twice-log-likelihood scale.

## Gaussian model

Each replicate draws a root from the limiting renewal excess distribution in (1). The recursion uses independent standard normals for the Haar contrasts, including the very same draw in the score and the cost. The mean squared root noise is integrated out. Nodes of length at most the cutoff are forced leaves.

~~~
g++ -std=c++17 -Wall -O3 risk.cpp -o /tmp/fraction_risk
/tmp/fraction_risk .4 16 .125 100000 123 > coarse.txt
/tmp/fraction_risk .4 16 .03125 100000 124 > fine.txt
/tmp/fraction_risk .4 24 .015625 60000 125 > check.txt
~~~

Columns are fraction, upper length, cutoff, replicates, seed, price, estimate and Monte Carlo standard error. Prices within a run use common random numbers. The standard errors exclude the two truncation errors. For lattice fractions the random excess in this code averages over phase.

## Actual samples

~~~
g++ -std=c++17 -Wall -O3 samples.cpp -o /tmp/priced_samples
/tmp/priced_samples 10000 5000 21 > samples.txt
/tmp/priced_samples 100000 2500 22 >> samples.txt
/tmp/priced_samples 1000000 1000 23 >> samples.txt
~~~

For $f(x)=1/2+x$, generate exact bin counts by conditional binomial splits, allowing the left fraction 0.4 only, minimum child width $n^{-2/3}$ and price 6. A bottom-up recursion finds the globally best pruning. The integrated squared error uses the exact projection bias $h^3/12$ in a leaf of width $h$. Columns are sample size, replicates, seed, mean $n^{2/3}L/J(f)$ and its Monte Carlo standard error.

## Minimum child width and critical price

The [paper](../../note/priced-trees.pdf) ([LaTeX](../../note/priced-trees.tex)) uses two further calculations. From this directory run

~~~
sh widths.sh > widths.dat
python3 critical.py > critical.txt
~~~

The first sweeps the minimum **child** width in local units. The argument to the simulator is the parent cutoff, so the script divides by 0.4. Equality has probability zero in the continuous root draw. Columns after the width are costs at prices 0, 2, 4 and 6. With zero price the exact mean is $0.4/(\mu\delta)+0.72\delta^2/(24\mu\,0.4^2)$, where $\mu=-0.4\log0.4-0.6\log0.6$.

The second calculation is no longer needed for the proof, since [Lean proves the same bounds](../../lean/PricedTree/Numbers.lean) by a smaller calculation. It bounds the Gaussian transition price by iterating discrete distributions. It uses integer and rational arithmetic in standard Python 3.9 or later. Run with assertions enabled. The inequalities and the rounding directions are in the paper. To build the PDF after regenerating the data, run `latexmk -pdf priced-trees.tex` in `oracle/note`.
