# Fixed-design check for G=x_+ + x_+^2/2 and target f=2x.
# Degree-five Gauss integration is exact for products of two pieces times f.
check_design <- function(m,adaptive){
  p <- (0:m)/m
  t <- if(adaptive)-2.5*log1p(p*expm1(-.4)) else p
  h <- diff(t)
  x <- as.vector(t[1:m]+outer(h,.5+c(-1,0,1)*sqrt(.15)))
  w <- as.vector(outer(h,c(5,8,5)/18))
  X <- pmax(outer(x,t[1:m],"-"),0)
  design <- qr(sqrt(w)*cbind(1,X+X^2/2))
  stopifnot(design$rank==m+1)
  bias <- sum(qr.resid(design,sqrt(w)*2*x)^2)*m^4
  target <- if(adaptive)(-expm1(-.4)/.4)^5/180 else -expm1(-2)/360
  tr <- sum(2*x*rowSums(qr.Q(design)^2))/m
  tr_target <- if(adaptive)2*(1/.4-1/expm1(.4)) else 1
  c(m=m,bias=bias,limit=target,bias_ratio=bias/target,trace_ratio=tr/tr_target)
}
for(adaptive in c(FALSE,TRUE)){
  tab <- t(vapply(2^(3:8),check_design,numeric(5),adaptive=adaptive))
  print(tab)
  stopifnot(abs(tab[6,"bias_ratio"]-1)<1e-5,abs(tab[6,"trace_ratio"]-1)<.01)
}
