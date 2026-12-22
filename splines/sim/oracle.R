oracle <- function(k,x) {
  f <- jh_density(k,x)
  bump <- function(t) 420*t^2*(1-t)^2*(1-2*t)*(t>0 & t<1)
  d <- switch(k,bump(x),2*bump((2*x)%%1),6*x,6*x-3,NULL,
    231/463*5*(1+3*x)^4*(1-x)^4*(2-6*x),-2*f,
    -6*(x-.5)*f/(1-(x-.5)^2),-6*x*(1-x^2)^2*35/16,NULL,
    -4*x*f,2*bump(2*x-.5),294*(1-x)^18*(1-20*x)+33*x^8*(9-10*x),
    3*bump((3*x)%%1))
  if(k==3) return(rep(2^(1/3),length(x)))
  ifelse(f>0,(d^2/(6*f))^(1/3),0)
}
