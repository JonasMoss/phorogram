# Densities: d, cdf, draw, norm2 = int f^2, J = int (f|f'|)^(2/3).
mk <- function(d, cdf, draw, lo, hi, N=2e6){ x <- seq(lo,hi,length.out=N+1); f <- d(x); m <- (f[-1]+f[-(N+1)])/2; h <- (hi-lo)/N
  list(d=d, cdf=cdf, draw=draw, norm2=sum(m^2)*h, J=sum((m*abs(diff(f))/h)^(2/3))*h) }
reject <- function(d, top) function(n){ x <- numeric(0); while(length(x)<n){ u <- runif(2*n); x <- c(x, u[runif(2*n)*top<d(u)]) }; x[1:n] }
mix <- function(w,m,s) list(d=function(x) rowSums(sapply(seq_along(w),function(i) w[i]*dnorm(x,m[i],s[i]))),
  cdf=function(x) rowSums(matrix(sapply(seq_along(w),function(i) w[i]*pnorm(x,m[i],s[i])),length(x))),
  draw=function(n){ i <- sample(seq_along(w),n,TRUE,w); rnorm(n,m[i],s[i]) })
wave <- function(A,k) mk(function(x) 1+A*cos(2*pi*k*x), function(x) x+A*sin(2*pi*k*x)/(2*pi*k), reject(function(x) 1+A*cos(2*pi*k*x),1+A), 0, 1)
sb <- mix(c(.75,.25),c(0,1.5),c(1,1/3)); pk <- function(x) .9+.1*dnorm(x,.5,.01)
laws <- list(
  uniform=mk(function(x) 0*x+1, function(x) x, runif, 0, 1),
  linear=mk(function(x) .5+x, function(x) (x+x^2)/2, function(n) (-1+sqrt(1+8*runif(n)))/2, 0, 1),
  wave1=wave(.8,1), wave3=wave(.7,3),
  peak=mk(pk, function(x) .9*x+.1*pnorm(x,.5,.01), function(n) ifelse(runif(n)<.9, runif(n), rnorm(n,.5,.01)), 0, 1),
  normal=mk(dnorm, pnorm, rnorm, -9, 9),
  skewbi=mk(sb$d, sb$cdf, sb$draw, -9, 9),
  logistic=mk(dlogis, plogis, rlogis, -40, 40), Laplace=mk(function(x) exp(-abs(x))/2, function(x) ifelse(x<0,exp(x)/2,1-exp(-x)/2), function(n) rexp(n)*sample(c(-1,1),n,TRUE), -40, 40))
loss <- function(t,h,law) law$norm2 + sum(h^2*diff(t)) - 2*sum(h*diff(law$cdf(t)))
