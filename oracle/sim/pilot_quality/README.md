# What a pilot error costs, to second order

Used in [implied-pilots.md](../../notes/implied-pilots.md). Run from this directory.

~~~sh
g++ -O3 -march=native -ffast-math -fopenmp response.cpp -o /tmp/response
g++ -O3 -march=native -ffast-math -fopenmp finite.cpp -o /tmp/finite
/tmp/response 32 1000 > response.txt
for d in line exp cosine; do /tmp/finite response.txt $d 1e5 300; done > finite.txt
~~~

About half a minute on 4 cores.

* `response.cpp`: the local model $t\,dt+dB$. The partition is the best one for a wrong target and pays the true loss. The errors are a wrong slope, waves, two waves
  together, and the noise of a normal kernel from the same or from fresh data. $q$ is the excess divided by the mean square of the error (waves) or of its slope (the others,
  where the row of two waves has the plain excess). `response` is the trace of the error in the histogram.
* `finite.cpp`: samples from $\frac12+x$, a truncated exponential and $1+0.8\cos2\pi x$, with the prediction from `response.txt`. Loss times $n^{2/3}$.

The oracle loss is 0.255 on this mesh and lower on finer ones. The effect of the mesh on $q$ was not studied.
