# Rscript plot.R out.png summary.csv raw files...
a <- commandArgs(TRUE); s <- read.csv(a[2]); s <- s[s$pilot == 0, ]
raw <- do.call(rbind, lapply(a[-(1:2)], read.csv)); raw <- raw[raw$pilot == 0, ]
k <- c("linear","beta22","exponential","normal","logistic","cauchy")
lab <- c("1/2 + x","Beta(2,2)","Exponential","Normal","Logistic","Cauchy")
col <- c("#0072B2","#E69F00","#009E73","#D55E00","#CC79A7","#56B4E9"); pch <- c(16,17,15,18,8,1)
png(a[1], 1500, 1150, res = 150); par(mfrow = c(2,2), mar = c(4.2,4.4,2.6,1), las = 1, cex.main = 1)
panel <- function(y, e, ylab, main, ylim, h = NA) {
  plot(NA, xlim = range(s$n), ylim = ylim, log = "x", xlab = "n", ylab = ylab, main = main)
  if (!is.na(h)) abline(h = h, lty = 2, col = "grey50")
  for (i in seq_along(k)) { d <- s[s$density == k[i], ]; d <- d[order(d$n), ]
    x <- d$n * 1.03^(i - 3.5); lines(x, d[[y]], col = col[i], type = "o", pch = pch[i])
    segments(x, d[[y]] - 2*d[[e]], x, d[[y]] + 2*d[[e]], col = col[i]) } }
panel("mean", "se", "mean bins", "Raw mean count differs by density", range(s$mean))
legend("topleft", lab, col = col, pch = pch, lty = 1, bty = "n", cex = .8)
panel("kappa_n", "kappa_se", expression(E*m / (n^{2/3} * I(f))), "Scaled by I(f), the means collapse", c(.55, 1))
panel("var_over_n", "var_se", "Var(m) / n", "Variance / n does not depend on f", c(0, .8))
r <- raw[raw$n == 10000, ]; p <- colSums(r[, c("s1","s2","s3","s4","s5")]) / sum(r$occupied)
b <- exp(-(1:5)) * (1:5)^(0:4) / factorial(1:5)
barplot(rbind(p, b), beside = TRUE, names.arg = 1:5, col = c("#0072B2","grey75"), border = NA, ylim = c(0,.42),
  xlab = "observations in the bin", ylab = "share of occupied bins", main = sprintf("Observations per bin, n = %d", 10000L))
legend("topright", c("simulated, all densities","Borel(1)"), fill = c("#0072B2","grey75"), border = NA, bty = "n")
invisible(dev.off())
