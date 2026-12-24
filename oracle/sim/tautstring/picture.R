# Figure for notes/taut-string.md. Rscript oracle/sim/tautstring/picture.R
source("oracle/sim/tautstring/string.R")
f <- function(x) .6*dnorm(x)+.4*dnorm(x,4,.7)
set.seed(9); n <- 200; x <- ifelse(runif(n)<.6, rnorm(n), rnorm(n,4,.7)); eps <- .06
a <- taut_string(x,eps); m <- length(a$t)
blue <- "#257de0"; orange <- "#f47230"; ink <- "#191919"; grey <- "#666666"; soft <- "#dce9f9"
png("oracle/notes/taut-string.png", width=2000, height=1900, res=220, type="cairo")
layout(matrix(1:2), heights=c(1.15,1)); xl <- range(x)+c(-.25,.25)
par(mar=c(.8,4,2.4,1), las=1, col.axis=grey, col.lab=grey, fg=grey, bty="n", cex.axis=.85, tcl=-.25, mgp=c(2.6,.6,0))
plot(NA, xlim=xl, ylim=c(-.12,1.12), xaxt="n", yaxt="n", xlab="", ylab="Distribution function")
axis(2, at=c(0,.5,1), lwd=0, lwd.ticks=1)
title("The string: the shortest path through the tube", col.main=ink, adj=0, cex.main=1.05, font.main=2)
e <- c(0,rep(eps,n-2),0)   # the string is tied at both ends
polygon(c(a$x,rev(a$x)), c(a$F-e,rev(a$F+e)), col=soft, border="#a9c9f0")
lines(a$x, a$F, col=grey, lwd=1.2); lines(a$t, a$S, col=blue, lwd=3)
u <- a$side>0; l <- a$side<0
points(a$t[u], a$S[u], pch=24, bg=orange, col="white", cex=1.35); points(a$t[l], a$S[l], pch=25, bg=blue, col="white", cex=1.35)
legend("bottomright", bty="n", inset=c(.01,.03), text.col=ink, cex=.85, y.intersp=1.15,
  legend=c("String","Empirical distribution function","Tube","Touches the upper wall, bends up","Touches the lower wall, bends down"),
  lwd=c(3,1.2,8,NA,NA), col=c(blue,grey,soft,"white","white"), pch=c(NA,NA,NA,24,25), pt.bg=c(NA,NA,NA,orange,blue), pt.cex=1.35)
par(mar=c(3.4,4,2.4,1))
plot(NA, xlim=xl, ylim=c(0,.4), xaxs="r", yaxs="i", xlab="", ylab="Density", yaxt="n")
axis(2, at=c(0,.1,.2,.3,.4), lwd=0, lwd.ticks=1); mtext("x", 1, 2, col=grey)
title("Its slope: a histogram, after correcting the bins at peaks, dips and ends", col.main=ink, adj=0, cex.main=1.05, font.main=2)
rect(a$t[-m], 0, a$t[-1], a$h, col=soft, border=blue, lwd=1.6)
fix <- abs(a$h-a$slope)>1e-9; segments(a$t[-m][fix], a$slope[fix], a$t[-1][fix], a$slope[fix], col=orange, lwd=2.4, lty=2)
z <- seq(xl[1],xl[2],length.out=500); lines(z, f(z), col=ink, lwd=1.6)
legend("topleft", bty="n", inset=c(.01,0), text.col=ink, cex=.85, y.intersp=1.15, legend=c("Bin height = share of the data / length","Slope of the string, where it differs","True density"),
  lwd=c(8,2.4,1.6), lty=c(1,2,1), col=c(soft,orange,ink))
invisible(dev.off())
cat(m-1,"bins\n"); print(data.frame(from=a$t[-m],to=a$t[-1],slope=a$slope,h=a$h),digits=3)
# The slope minimizes  sum(s^2 w)/2 - sum(s p) + eps*TV(s)  over step functions on the gaps.
w <- diff(a$x); p <- diff(a$F); J <- function(s) sum(s^2*w)/2-sum(s*p)+eps*sum(abs(diff(s)))
s <- a$slope[findInterval(a$x[-n],a$t)]; set.seed(1)
d <- min(replicate(2e4,{ i <- sort(sample(n-1,2)); v <- s; v[i[1]:i[2]] <- v[i[1]:i[2]]+rnorm(1)*10^runif(1,-5,-1); J(v)-J(s)}))
o <- optim(s, J, method="BFGS", control=list(maxit=500))$value-J(s); cat("smallest change of the objective:", d, o, "\n")
