# Mean loss divided by the mean loss of the best histogram on the finest grid, with standard errors.
d <- read.csv(gzfile("grid_check.csv.gz"))
v <- c("grid", "pinned", "r1", "r4", "r16")
law <- c("1/2+x", "1+0.8 cos 2 pi x", "1+0.8 cos 4 pi x", "exponential(4)")
out <- do.call(rbind, lapply(split(d, list(d[["n"]], d[["law"]]), drop = TRUE), function(x) {
  m <- mean(x$free)
  r <- sapply(v, function(j) mean(x[[j]]) / m)
  s <- sapply(v, function(j) sd(x[[j]] - r[[j]] * x$free) / (m * sqrt(nrow(x))))
  data.frame(law = law[x$law[1] + 1], n = x[["n"]][1], G = x$G[1], reps = nrow(x),
             as.list(round(r, 2)), se = round(max(s), 2), k = round(mean(x$k), 1),
             bins = round(mean(x$bins), 1))
}))
print(out, row.names = FALSE)
