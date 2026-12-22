# Rscript plot.R out.png est.csv prediction.csv kappa b1 b0
a <- commandArgs(TRUE); e <- read.csv(a[2]); p <- read.csv(a[3]); k <- as.numeric(a[4:6]); e <- e[e$N >= 1, ]
cert <- grepl("*", p$density, fixed = TRUE); d <- sub("*", "", p$density, fixed = TRUE)
nm <- c("linear","beta22","exponential","normal","logistic","cauchy"); lab <- c("1/2 + x","Beta(2,2)","Exponential","Normal","Logistic","Cauchy")
col <- c("#0072B2","#E69F00","#009E73","#D55E00","#CC79A7","#56B4E9"); pch <- c(16,17,15,18,8,1)
bars <- function(x, y, s, ...) { points(x, y, ...); segments(x, y - 2*s, x, y + 2*s, ...) }
png(a[1], 1500, 1150, res = 150); par(mfrow = c(2,2), mar = c(4.2,4.4,2.6,1), las = 1, cex.main = 1)
plot(NA, xlim = c(1, 1e5), ylim = c(.45, .95), log = "x", xlab = "N, observations per local unit", ylab = expression(M(N)/sqrt(N)), main = "Bins per unit length")
x <- 10^seq(1, 5, .02); lines(x, k[1] + (k[2]*log(x) + k[3])/sqrt(x), col = "grey50"); abline(h = k[1], lty = 2, col = "grey50")
bars(e$N, e$M/sqrt(e$N), e$Mse/sqrt(e$N), pch = 16)
legend("topright", c("simulated","fit","its limit"), pch = c(16,NA,NA), lty = c(NA,1,2), col = c("black","grey50","grey50"), bty = "n")
plot(NA, xlim = range(p$n), ylim = c(.93, 1.07), log = "x", xlab = "n", ylab = "observed / predicted mean", main = "One function predicts all densities"); abline(h = 1, lty = 2, col = "grey50")
for (i in seq_along(nm)) { q <- p[!cert & d == nm[i], ]; q <- q[order(q$n), ]; z <- q$n*1.04^(i - 3.5)
  lines(z, q$mean/q$predicted, col = col[i]); bars(z, q$mean/q$predicted, q$se/q$predicted, col = col[i], pch = pch[i]) }
legend("bottomright", lab, col = col, pch = pch, bty = "n", ncol = 2, cex = .8)
plot(NA, xlim = c(1, 1000), ylim = c(.2, .45), log = "x", xlab = "N", ylab = "V(N) / N", main = "Variance per unit length"); bars(e$N, e$V/e$N, e$Vse/e$N, pch = 16)
plot(NA, xlim = c(1, 1000), ylim = c(.3, .85), log = "x", xlab = "N", ylab = "share of bins", main = "Bins with one observation"); abline(h = exp(-1), lty = 2, col = "grey50")
bars(e$N, e$p1, e$p1se, pch = 16); legend("topright", "Borel limit 1/e", lty = 2, col = "grey50", bty = "n")
invisible(dev.off())
