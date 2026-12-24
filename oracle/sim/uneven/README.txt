Tests for oracle/notes/uneven-menus.md.

gain.py, gain.txt      the gain when a cluster of knots is replaced by a kink point (Lemma 6), and the
                       number and shape of the zeta-maxima of a walk (Lemma 4). Numpy, one core, seconds.
uneven.cpp, uneven.txt the height that uneven menus miss at the kinks of the free optimum, and their cost.
                       g++ -O3 -march=native -ffast-math -o uneven uneven.cpp; ./uneven 64 4096 20 60 1
                       (two minutes, one core).
