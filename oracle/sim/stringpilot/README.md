# The taut string as a pilot

`pilot.cpp` draws samples from three densities on $[0,1]$, computes the taut string with tube $n^{-1/2}$, and fits the best grid histogram to several pilots made from it. `results.csv` has the loss of the final histogram, its standard error, and the error of the pilot, all times $n^{2/3}/\int(f|f'|)^{2/3}$. The note is [string-pilot.md](../../notes/string-pilot.md).

    g++ -O3 -march=native -o pilot pilot.cpp
    ./pilot DENSITY N SAMPLES SEED

Densities: 1 has one peak, 2 has two equal peaks, 3 has a wide and a narrow peak. The table uses seeds 1 to 4 with 50 samples each at $n=10^3$ and 25 each for larger $n$. It takes about a minute on four cores.

With a fifth argument `pilot` tries chords over $k$ bins of the string instead of smoothing (`chords.csv`, same seeds). `local.cpp` does the same in the local model, and also uses the fitted histogram as the next pilot (`local.csv`, seeds 1 to 4 with 250 runs each, grid step 0.02).

`choose.cpp` chooses $k$ from the data (`choose.csv`, seeds 1 to 4, same sample sizes as above), and `zones.cpp` splits errors by place. `score.cpp` tries scores that leave out the turns, and one for the final histogram (`score.csv`). The note is [string-pilot-k.md](../../notes/string-pilot-k.md). `versus.cpp` compares with the string slope rule in [sim/slope/duel](../slope/duel) (`versus.csv`). `faces.py` checks the formula for the mean number of edges in [string-pilot-samples.md](../../notes/string-pilot-samples.md).

    ./pilot DENSITY N SAMPLES SEED chords
    ./local RUNS SEED STEP
    python3 collect.py DIR
