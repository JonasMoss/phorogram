# Reconstruct each cell directly, with no count tree or prefix sums.
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
set.seed(3426)
for(f in c("histogram","linear","exponential","quadratic")){
  for(n in c(3,88,500,5000)){
    x <- c(0,1,rbeta(n-2,2,15))
    p <- spline_fit(x,f,pilot_mode="sliding")
    y <- spline_coord(x,f)
    a <- p$pilot
    B <- length(a$multiplier)
    s <- a$order
    k <- 2^s
    w <- spline_signs(s)
    eps <- 1/log(exp(1)*n)
    for(i in seq_along(a$intensity)){
      mult <- a$multiplier[ceiling(i/(8*k))]
      b <- B*mult
      j <- ceiling(i*mult/8)
      cnt <- tabulate(pmax(1,ceiling(y*k*b)),k*b)
      starts <- max(1,j-k+1):min(j,k*b-k+1)
      vals <- vapply(starts,function(start){
        ii <- start+0:(k-1)
        u <- cnt[ii]*spline_jac((ii-.5)/(k*b),f)/n
        c(b*sum(u),(c(4,32,512)[s]*b^(s+1)*sum(u*w))^2)
      },numeric(2))
      z <- rowMeans(vals)
      v <- (z[2]/(c(6,180,5040)[s]*(z[1]+eps)*spline_jac((j-.5)/(k*b),f)))^(1/(2*s+1))
      stopifnot(abs(max(eps,min(v,1/eps))-a$intensity[i])<1e-6)
    }
    m <- length(a$knots)-1
    cdf <- c(0,cumsum(a$intensity))/sum(a$intensity)
    stopifnot(max(abs(approx(seq(0,1,length.out=length(cdf)),cdf,a$knots)$y-(0:m)/m))<1e-10)
  }
  cat(f,"sliding intensity and quantile checks passed.\n")
}
