a <- function(u) (6/(.5+1.5*u^6))^(1/3)*u^2
B <- max(1,integrate(function(u)3*u^2*a(u),0,1,rel.tol=1e-12)$value)
H <- integrate(function(u)9*(.5+1.5*u^6)*(B-a(u))^2*((.5+1.5*u^6)/6)^(1/3),
               0,1,rel.tol=1e-12)$value
pilot <- function(C,n){
 b <- nrow(C)
 d <- (2*b*diff(sqrt((C+3/8)*b/n)))^2
 (pmax((rbind(d[1,],d)+rbind(d,d[b-1,]))/2-2*b^3/n,0)/6)^(1/3)
}
# Sequential binomials support sample sizes above the integer limit.
counts <- function(n,p,R){
 K <- length(p)
 left <- rev(cumsum(rev(p)))
 C <- matrix(0,K,R)
 m <- rep(n,R)
 for(j in 1:(K-1)){
   C[j,] <- rbinom(R,m,p[j]/left[j])
   m <- m-C[j,]
 }
 C[K,] <- m
 C
}
