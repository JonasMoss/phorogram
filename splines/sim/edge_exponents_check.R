source("sim/edge_exponents.R")
set.seed(3751)
limits <- c(-.49,4)
for(s in 1:3){
  z <- edge_contrast(s)
  stopifnot(abs(sum(z)-1)<1e-12)
  for(j in seq_len(s-1))stopifnot(abs(sum(z*2^(-j*(0:(s-1)))))<1e-12)
  x <- c(0,1,.25,.5,.75,rbeta(1000,.8,2))
  a <- edge_exponents(x,s,limits)
  H <- 2^(-(0:(ceiling(log2(length(x)))+s)))
  for(i in 1:2){
    d <- if(i==1)x else 1-x
    direct <- vapply(H,function(h)sum(d<=h),0)
    stopifnot(identical(a[[i]],edge_from_counts(direct,length(x),s,limits)))
  }
}
# Exact marginal law of the left endpoint counts, avoiding full samples.
# Test f=.5+3x(1-x) and f proportional to x^(-.3)(1+2x).
dists <- list(bump=function(t).5*t+1.5*t^2-t^3,
              pole=function(t)(t^.7/.7+2*t^1.7/1.7)/(1/.7+2/1.7))
for(k in seq_along(dists)){
  cat(names(dists)[k]," true a =",c(0,-.3)[k],"\n")
  for(n in c(1000,100000,10000000)){
    H <- 2^(-(0:(ceiling(log2(n))+3L)))
    p <- dists[[k]](H)
    cells <- rmultinom(5000,n,-diff(c(p,0)))
    cnt <- cells
    for(j in (nrow(cnt)-1L):1)cnt[j,] <- cells[j,]+cnt[j+1L,]
    for(s in 1:3){
      z <- edge_from_counts(cnt,n,s,limits)
      cat("n",n,"order",s,"median H",median(z$width),"mean / RMSE",
          round(c(mean(z$exponent),sqrt(mean((z$exponent-c(0,-.3)[k])^2))),4),"\n")
    }
  }
}
