// Use the original pool's pilot and CV code. Run in separate processes,
// since pools.c stores the sample and its moments in file-scope variables.
#define main pool_program
#include "../../pools/pools.c"
#undef main

int pooled(int size, double *x, int g, double *q) {
    n = size;
    X = x;
    int levels = top(n)+(n <= 500 ? 2 : 1);
    int order = (int)ceil(36*(1<<levels)/M_PI);
    if (order > MAXK) return 0;
    moments(order);
    lmoments(1<<levels);
    int families[] = {0, 1, 2, 4};
    Pilot winner = {.cv=1e300};
    for (int f = 0; f < 4; ++f) {
        for (int j = 0; j <= levels; ++j) {
            Pilot p = make(families[f], 1<<j);
            if (p.cv < winner.cv) {
                free(winner.c);
                winner = p;
            } else free(p.c);
        }
    }
    for (int i = 0; i <= g; ++i) q[i] = mass(&winner, (double)i/g);
    free(winner.c);
    return 1;
}

// Same at-most-B-bin objective as budget2/cap.cpp. Precompute costs once
// and recover the minimizers only for the endpoints on the optimal path.
int capped(int g, const double *m, const double *q, int cap, int *path) {
    int stride = g+1, length = 0;
    double *cost = malloc(sizeof(double)*stride*stride);
    double *dp = malloc(sizeof(double)*(cap+1)*stride);
    if (!cost || !dp) goto cleanup;
    for (int j = 1; j <= g; ++j) {
        for (int i = 0; i < j; ++i) {
            double p = m[j]-m[i];
            cost[j*stride+i] = p*g/(j-i)*(p-2*(q[j]-q[i]));
        }
    }
    dp[0] = 0;
    for (int j = 1; j <= g; ++j) dp[j] = 1e300;
    int count = 1;
    for (int b = 1; b <= cap; ++b) {
        const double *prev = dp+(b-1)*stride;
        for (int j = b; j <= g; ++j) {
            double best = 1e300;
            #pragma omp simd reduction(min:best)
            for (int i = b-1; i < j; ++i) {
                double value = prev[i]+cost[j*stride+i];
                if (value < best) best = value;
            }
            dp[b*stride+j] = best;
        }
        if (dp[b*stride+g] < dp[count*stride+g]) count = b;
    }
    int j = g;
    path[length++] = g;
    for (int b = count; b > 0; --b) {
        int start = b-1;
        double best = 1e300;
        for (int i = b-1; i < j; ++i) {
            double v = dp[(b-1)*stride+i]+cost[j*stride+i];
            if (v < best) {best = v; start = i;}
        }
        path[length++] = start;
        j = start;
    }
cleanup:
    free(cost);
    free(dp);
    return length;
}
