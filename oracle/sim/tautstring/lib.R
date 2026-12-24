# Taut string histogram of Davies and Kovac (2004), package ftnonpar 0.1-88.
# pmden returns the height on each of the n-1 gaps between sorted observations.
# A bin is a run of gaps between two knots of the string. With extrema.mean=TRUE
# the height is (number of gaps)/((n-1)*length), so the fit is a histogram.
# gauss_mix without the packages that the rest of the file needs.
for(e in parse("splines/sim/audit_lib.R")) if(is.call(e) && identical(e[[2]],quote(gauss_mix))) eval(e)
source("oracle/sim/bd/laws.R")
ts_fit <- function(x, bandwidth=-1){
  o <- ftnonpar::pmden(x, bandwidth=bandwidth, maxkuipnr=19)
  k <- o$ind; list(t=sort(x)[k], h=o$y[k[-length(k)]], modes=o$nmax, eps=max(o$widthes))
}
# The automatic choice of the tube does not always finish. NULL after `limit` seconds.
ts_auto <- function(x, limit=20) tryCatch({
  setTimeLimit(elapsed=limit, transient=TRUE); on.exit(setTimeLimit(elapsed=Inf)); ts_fit(x)}, error=function(e) NULL)
# Integrated squared error on the line, from the exact distribution function.
ise <- function(fit, law) law$norm2 + sum(fit$h*(fit$h*diff(fit$t) - 2*diff(law$cdf(fit$t))))
# Integrals of (f|f'|)^(2/3), f'^2 and f'^(2/3) f^(-1/3), by quantile substitution x = F^-1(u).
rates <- function(d, lo, hi, N=4e6){
  x <- seq(lo, hi, length.out=N+1); f <- d(x); g <- abs(diff(f))/diff(x); m <- (f[-1]+f[-(N+1)])/2
  c(I=sum((m*g)^(2/3))*(hi-lo)/N, R=sum(g^2)*(hi-lo)/N, K=sum(ifelse(m>0,g^(2/3)*m^(-1/3),0))*(hi-lo)/N)
}
