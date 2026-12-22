# Equal-width plug-in on [0,1]. Source sim/methods.R first.
regular_plugin <- function(x) {
 n <- length(x)
 stopifnot(n>0,all(is.finite(x)),all(x>=0 & x<=1))
 K <- 2*max(2,round(2*n^.2))
 F <- hist_fit(x,grid(K))$y
 scale_one <- function(f){
  b <- length(f)
  # Unbiased for squared differences of population heights, then pool.
  d <- (b*diff(f))^2 - b^3*(f[-1]+f[-b])/n
  (max(0,mean(d))*n/max(1,n-1)/6)^(1/3)
 }
 a <- (scale_one(F)+scale_one(rowMeans(matrix(F,ncol=2,byrow=TRUE))))/2
 a <- a+n^(-1/6)*max(0,1-a)
 hist_fit(x,grid(max(1,round(n^(1/3)*a))))
}
