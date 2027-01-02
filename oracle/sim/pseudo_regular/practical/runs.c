// Optional accelerator for the same recurrence as estimator._numpy_path.
// m[j] is cumulative empirical mass, q[j] is cumulative pilot mass.
// path must hold g+1 integers. Returns the number of edges, in reverse order.
#include <math.h>
#include <stdlib.h>

int run_path(int g, const double *m, const double *q, double price,
             int minimum, int *path) {
    // state[j, i] stores the cost through i with last width j-i.
    // Only entries with i >= j-i and reachable i are ever read.
    int stride = g+1;
    double *state = price > 0 ? malloc(sizeof(double)*stride*stride) : NULL;
    double *best = malloc(sizeof(double)*stride);
    int *parent = malloc(sizeof(int)*stride);
    int length = 0;
    if ((!state && price > 0) || !best || !parent) goto cleanup;
    best[0] = -price;
    for (int j = 1; j <= g; ++j) {
        best[j] = INFINITY;
        for (int i = 0; i <= j-minimum; ++i) {
            int d = j-i;
            double prev = best[i]+price;
            if (state && i >= d && state[j*stride+i] < prev) prev = state[j*stride+i];
            double p = m[j]-m[i];
            double cost = prev + p*(p-2*(q[j]-q[i]))*((double)g/d);
            if (state && j+d <= g) state[(j+d)*stride+j] = cost;
            if (cost < best[j]-1e-14) {
                best[j] = cost;
                parent[j] = i;
            }
        }
    }
    int j = g;
    path[length++] = j;
    while (j) {
        int d = j-parent[j];
        while (1) {
            int i = j-d;
            path[length++] = i;
            int more = state && i >= d && state[j*stride+i] <= best[i]+price;
            j = i;
            if (!more) break;
        }
    }
cleanup:
    free(state);
    free(best);
    free(parent);
    return length;
}
