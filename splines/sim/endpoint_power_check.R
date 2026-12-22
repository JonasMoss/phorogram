# Exact raw MISE for a histogram plus one pole, using a bounded contrast.
# f(x) = (1-alpha)/2 * x^(-alpha) + x. No random draws are needed.
power_check <- function(m,alpha=.4){
  h <- 1/m
  n <- m^3
  grid <- (0:m)*h
  mid <- grid[-1]-h/2
  integral <- function(k)diff(grid^(1+k))/(1+k)
  p <- integral(-alpha)
  prob <- (1-alpha)*p/2+h*mid
  R2 <- sum(integral(-2*alpha)-p^2/h)
  ER <- sum(integral(1-alpha)-p*mid)
  Mp <- h^(.5-alpha)*(2^alpha-1)/(1-alpha)
  Mg <- -h^1.5/4
  EY <- (1-alpha)*Mp/2+Mg
  varY <- prob[1]/h-EY^2
  bias <- h^2/12-2*Mg/Mp*ER+(Mg/Mp)^2*R2
  regular <- (m-sum(prob^2)/h)/n
  edge <- R2*varY/(n*Mp^2)
  stopifnot(abs(sum(prob)-1)<1e-12, min(prob)>0, R2>0, varY>0, bias>=0)
  c(m=m,bias=m^2*bias,regular=m^2*regular,edge=m^2*edge,
    total=m^2*(bias+regular+edge))
}
a <- t(vapply(2^c(3,6,9,12,15,19),power_check,numeric(5)))
print(a)
stopifnot(abs(tail(a[,"total"],1)-13/12)<.002,
          abs(tail(a[,"bias"],1)-1/12)<.0001)
# First two dyadically scaled contrasts have moment ratio 2^(alpha-1).
for(alpha in c(.05,.25,.4,.49)){
  vals <- vapply(0:1,function(i){
    L <- 2^(-i)
    (2*(L/2)^(1-alpha)-L^(1-alpha))/(1-alpha)
  },0)
  stopifnot(abs(log2(vals[2]/vals[1])+1-alpha)<1e-12)
}
cat("Bounded-contrast MISE and exponent moment checks passed.\n")
