# What a pilot error costs, to second order

Used in [implied-pilots.md](../../notes/implied-pilots.md). Run from this directory, `$T` is a scratch directory.

~~~sh
for x in response finite mesh; do g++ -O3 -march=native -ffast-math -fopenmp $x.cpp -o $T/$x; done
$T/response 128 250 > response.txt
for n in "1e4 600" "1e5 500"; do for d in line exp cosine; do $T/finite response.txt $d $n; done; done > finite.txt
$T/mesh 128 120 400 8 5000 tilt 32 64 128 > mesh.txt
$T/mesh 512 700 100 4 20000 t2 32 64 128 256 512 >> mesh.txt
python3 lipschitz.py > lipschitz.txt
~~~

The first two take about two minutes on 4 cores, the runs on several meshes longer.

* `response.cpp`: the local model $t\,dt+dB$. The partition is the best one for a wrong target and pays the true loss. The errors are a wrong slope, waves, two waves
  together, and the noise of a normal kernel from the same or from fresh data. $q$ is the excess divided by the mean square of the error (waves) or of its slope (the others,
  where the row of two waves has the plain excess). `response` is the trace of the error in the histogram. `response32.txt` is an older run on a mesh of 1/32 with 1000 paths, the one that [pilot_tuning](../pilot_tuning/README.md) used.
* `mesh.cpp`: the same model on several meshes with common noise, written by a referee. `tilt` and `trace` give $c$ of the note. The second run is with a longest bin of 4, which changes nothing.
* `finite.cpp`: samples from $\frac12+x$, a truncated exponential and $1+0.8\cos2\pi x$, with the prediction from `response.txt`. Loss times $n^{2/3}$.
* `lipschitz.py`: Theorem 3 of the note in a small example, and its lemma at 599 ties. The largest ratio is 4.0, the bound 16/3.
