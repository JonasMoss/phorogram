Certified solver and simulations for ../../local-model.md. Rtools g++ on the path, output folders of your choice.

g++ -O3 -fopenmp -static local.cpp -o local.exe        windows of the local model
g++ -O3 -fopenmp -static compare.cpp -o compare.exe    certified fits of samples, with ../countlaw on the same data
g++ -O3 -fopenmp -static brute.cpp -o brute.exe        solver against enumeration on small samples
bash run.sh <folder> <threads>                         windows of length 16 (hours; blocks are independent)
./local.exe 30 48 8000 9 2 <long folder>/n30_0 1       long windows (rates 1, 3, 10, 30, 100)

python estimate.py <folder> est16.csv 5                M, V, covariance, edge excess, share of one (5: covariance cutoff)
python estimate.py <long folder> est48.csv 10
python merge.py est16.csv est48.csv local.csv
python fit.py <folder> <smallest N> [<long folder>]    limit and finite-N law of M/sqrt(N)
python extra.py <folder>                               covariance cutoff, C/M, law of the share of one
python tube.py <folder>, python fit2.py <folder>       density of X near zero, bin sizes
python compare_report.py <compare files>               reliability of the old solver (comparison.txt)
python predict.py local.csv ../countlaw/runs.csv+<certified files> prediction.csv
Rscript plot.R local-model.png local.csv prediction.csv 0.535 0.24 0.413

A count of -1 marks a window over the memory limit. These windows have many bins, so leaving them out biases the mean.
Rerun each alone: LIMIT=25000000 ./local.exe 1000 16 1 5 1 <folder>/n1000_h41 41
Environment: V=1 prints the stages, NOCONTACT=1 and NOSTAT=1 switch off pruning rules, LIMIT is the largest number of stored bins.
