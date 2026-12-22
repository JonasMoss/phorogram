# Numerical evaluation of the excursion formula. No Brownian simulation.
# Positive zeros of Ai(-x) via J_{-1/3}+J_{1/3}.
f <- function(u) besselJ(u,-1/3)+besselJ(u,1/3)
a <- vapply(1:25000,function(i)uniroot(f,c(i-.5,i)*pi,tol=1e-12)$root,0.)
lambda <- (1.5*a)^(2/3)/2^(1/3)
# Taylor up to the second moment at the origin, spectral sum elsewhere.
xx <- exp(seq(log(.002),log(20),length.out=2000))
yy <- sqrt(2*pi)*xx*vapply(xx,function(v)sum(exp(-lambda*v^(2/3))),0.)
spl <- splinefun(log(xx),log(yy))
psi <- function(t){
 y <- 1-sqrt(pi/8)*t+5*t*t/24
 ok <- t>=.002
 y[ok] <- exp(spl(log(t[ok])))
 y
}
survive <- function(L) exp(-L^3/24)*psi(L^1.5)
print(data.frame(L=c(.5,1,2,3),prob=survive(c(.5,1,2,3))))
# Gaussian quadrature by diagonalizing the Legendre recurrence.
quad <- function(n){
 k <- 1:(n-1)
 A <- diag(0,n)
 A[cbind(k,k+1)] <- k/sqrt(4*k*k-1)
 e <- eigen(A+t(A),symmetric=TRUE)
 list(x=(e$values+1)/2,w=e$vectors[1,]^2)
}
compute <- function(n){
 g <- quad(n)
 x <- g$x
 w <- g$w
 u <- sin(pi*x/2)^2
 avg <- function(t,gain=TRUE){
  Y <- outer(t,u^1.5)
  Z <- outer(t,(1-u)^1.5)
  drop((psi(Y)*psi(Z))%*%(pi*w*if(gain) u*(1-u) else 1))*exp(-t*t/24)
 }
 for(L in c(.5,1,2,3)){
  p <- L^1.5/(2*sqrt(2*pi))*sum(w*avg(L^1.5*x,FALSE))
  stopifnot(abs(p+survive(L)-1)<1e-6)
 }
 bound <- function(T){
  t <- as.vector(outer((T*x)^1.5,x))
  v <- as.vector(outer(w*x^3,w*(1-x^2)))
  1/T+T^2/60-T^3.5/(16*sqrt(2*pi))*sum(v*avg(t))
 }
 print(optimize(bound,c(2,5),tol=1e-6))
}
compute(24)
compute(48)
