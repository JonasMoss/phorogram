# SJ bandwidth of the sample divided by 2^level, against the window [(n+1)^-.3/10, (n+1)^-.1]. Rscript clip.R n samples
a <- commandArgs(TRUE); n <- as.numeric(a[1]); R <- as.integer(a[2]); set.seed(n)
q <- (2/3)^(0:7)
L <- list(gaussian=list(1,0,1),skewed=list(c(.2,.2,.6),c(0,.5,13/12),c(1,2/3,5/9)),
 strongly_skewed=list(rep(.125,8),3*(q-1),q),kurtotic=list(c(2/3,1/3),c(0,0),c(1,.1)),
 outlier=list(c(.1,.9),c(0,0),c(1,.1)),bimodal=list(c(.5,.5),c(-1,1),c(2/3,2/3)),
 separated=list(c(.5,.5),c(-1.5,1.5),c(.5,.5)),skewed_bimodal=list(c(.75,.25),c(0,1.5),c(1,1/3)),
 trimodal=list(c(.45,.45,.1),c(-1.2,1.2,0),c(.6,.6,.25)),
 claw=list(c(.5,rep(.1,5)),c(0,(0:4)/2-1),c(1,rep(.1,5))),cauchy=NULL)
# number of pairs within r, from the sorted sample
pairs <- function(x,r) sum(as.numeric(findInterval(x+r,x)-seq_along(x)))
level <- function(x){ x <- sort(x); k <- -30; while(2*2*pairs(x,2^k) < length(x)*(length(x)-1)) k <- k+1; k }
lo <- (n+1)^-.3/10; hi <- (n+1)^-.1
for (w in names(L)) { l <- L[[w]]
 z <- replicate(R,{ x <- if (is.null(l)) rcauchy(n) else {i <- sample(length(l[[1]]),n,TRUE,l[[1]]); rnorm(n,l[[2]][i],l[[3]][i])}
  k <- level(x); y <- x/2^k
  b <- if (is.null(l)) bw.SJ(y[abs(y)<50],nb=20000) else bw.SJ(y,nb=4000); c(k,b) })
 cat(sprintf("%-16s n=%g level %d..%d  SJ/lo %.1f..%.1f  SJ/hi %.2f..%.2f clipped %d/%d\n",w,n,min(z[1,]),max(z[1,]),
  min(z[2,])/lo,max(z[2,])/lo,min(z[2,])/hi,max(z[2,])/hi,sum(z[2,]<lo|z[2,]>hi),R)) }
