# Standalone check of the asymptotic coefficient on f=.2+1.6x.
f <- function(x) .2+1.6*x
g <- 1.6
a <- function(x) (g^2/(6*f(x)))^(1/3)
ap <- function(x) -a(x)*g/(3*f(x))
w <- function(x) 3*f(x)/a(x)
B <- max(1,integrate(a,0,1)$value)
psi <- function(x) w(x)*(B-a(x))
psip <- function(x) 4*g/(3*f(x))*psi(x)-w(x)*ap(x)
bias <- function(x) a(x)*(5/2*5*g^2/(48*f(x)^2)-1024*f(x)/(8*g^2))
M <- function(x) 7/48*ap(x)^2 + 11/144*1024*a(x)^2*f(x)/g^2
E <- function(fun) integrate(fun,0,1,rel.tol=1e-10)$value
L <- E(function(x) psi(x)*bias(x)-5/24*psip(x)*ap(x)-5/48*psi(x)*4*a(x)*g^2/(9*f(x)^2))+
  5/4*(psi(0)*ap(0)-psi(1)*ap(1))
G <- L-E(function(x) w(x)*(2*B/a(x)-1)*M(x))
H <- E(function(x) w(x)*(B-a(x))^2)
print(c(G=G,H=H,coefficient=-G/H))
pilot <- function(C,n){
 b <- nrow(C)
 d <- (2*b*diff(sqrt((C+3/8)*b/n)))^2
 ((pmax((rbind(d[1,],d)+rbind(d,d[b-1,]))/2-2*b^3/n,0))/6)^(1/3)
}
set.seed(52319)
for(K in c(64,128,256)){
 n <- K^5/1024
 F <- f(((1:K)-.5)/K)
 C <- rmultinom(4000,n,F/K)
 i <- seq(1,K,2)
 U <- (pilot(C,n)+pilot(C[i,]+C[i+1,],n)[rep(1:(K/2),each=2),])/2
 d <- matrix(pmax(1,colMeans(U)),K,ncol(U),byrow=TRUE)-U
 score <- function(t) colMeans((F-g^2/(6*(U+t*d)^3))*d)
 root <- uniroot(function(t)mean(score(t)),c(1/K^3,1),tol=1e-11)$root
 se <- sd(score(root))/sqrt(ncol(U))/mean(g^2*d^2/(2*(U+root*d)^4))
 print(c(K=K,eta=root,scaled=root*K^2,se_scaled=se*K^2))
}
