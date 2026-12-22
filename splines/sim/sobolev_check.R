source("sim/spline_knots.R")
source("sim/sobolev_select.R")

# Check score (5) on every histogram count vector and its exact expectation.
n <- 8
t <- c(0,.2,.6,1)
p <- c(.1,.4,.5)
N <- t(combn(n+2,2,function(j)diff(c(0,j,n+3))-1))
probs <- apply(N,1,dmultinom,prob=p)
scores <- apply(N,1,function(z)
  sobolev_score(rep(c(.1,.4,.8),z),t,"histogram"))
norm2 <- sum(p^2/diff(t))
risk <- sum(p*(1-p)/diff(t))/n
stopifnot(abs(sum(probs*scores)+norm2-risk-2*norm2/n)<1e-12)
cat("Exact score expectation passed.\n")
rough <- sobolev_select(c(0,1,seq(.01,.99,length.out=98)^3),"histogram",smoothness=.4)
stopifnot(abs(sum(rough$y*diff(rough$t))-1)<1e-12,
          abs(mean(rough$selection$intensity)*100^(1/1.8)-length(rough$y))<1e-10)

# Check the selector and agreement with the raw fitted basis sums.
set.seed(137)
for(f in c("linear","exponential","quadratic","histogram")){
  for(n in c(5,1000)){
    x <- c(0,1,rbeta(n-2,1,3))
    fit <- sobolev_select(x,f)
    a <- fit$selection
    G <- as.matrix(expand.grid(rep(list(a$options),length(a$counts))))
    vals <- apply(G,1,function(k)sobolev_score(x,sobolev_grid(k),f))
    stopifnot(abs(a$score-min(vals))<1e-10,abs(a$score-sobolev_score(x,fit$raw_t,f))<1e-10)
    if(n==5 && f!="histogram"){
      # K(x,x) from a unit empirical point mass, independent banded solver.
      at <- function(x,z){
        p <- spline_fit(x,f,knots=fit$raw_t)
        if(f=="quadratic")quadratic_eval(p$raw_t,p$power,z) else
          approx(spline_coord(p$raw_t,f),p$raw_y,spline_coord(z,f),rule=2)$y
      }
      diagK <- vapply(x,function(z)at(rep(z,3),z),0)
      stopifnot(abs(-mean(at(x,x))+2*mean(diagK)/n-a$score)<1e-9)
    }
  }
  cat(f,"selector passed. Selected counts at n=1000:",a$counts,"\n")
  if(f!="histogram"){
    mixed <- sobolev_select(x,f,smoothness=1)
    stopifnot(length(mixed$selection$counts)>1,
              abs(mixed$selection$score-sobolev_score(x,mixed$raw_t,f))<1e-9)
  }
}

# Check the fixed-grid projection shift on a positive-measure zero set.
# f=24(1/2-x)_+^2, G=x_+ + 3x_+^2, T=I+6J. Here D is nonzero on Z.
# First calculate the limiting shift and bias constants via quadrature.
rule <- function(k){
  i <- seq_len(k-1)
  a <- matrix(0,k,k)
  a[cbind(i,i+1)] <- i/sqrt(4*i^2-1)
  eig <- eigen(a+t(a),symmetric=TRUE)
  list(x=(1+eig$values)/2,w=eig$vectors[1,]^2)
}
z <- rule(160)
Dright <- (192*exp(-3)-48)*exp(-3*z$x)
b <- outer(Dright,(z$x^2-z$x+1/6)/2)
w <- outer(z$w,z$w)/2
tau <- uniroot(function(t)sum(w*pmax(0,t+b))-t,c(0,10),tol=1e-13)$root
left <- 192^2*(1-exp(-6))/12/720
raw <- left+sum(w*b^2)
projected <- left+tau^2/2+sum(w*pmax(0,-b-tau)^2)
# A separate population projection with the original translates. Work in
# scaled error coordinates to avoid subtracting two nearly equal masses.
population <- function(m){
  gl <- rule(40)
  knots <- (0:(m-1))/m
  x <- as.vector(outer(gl$x/m,knots,"+"))
  y <- 24*pmax(0,.5-x)^2
  weight <- rep(gl$w/m,m)
  a <- pmax(outer(x,knots,"-"),0)
  qrV <- qr(sqrt(weight)*cbind(1,a+3*a^2),tol=1e-12)
  e <- m^2*qr.resid(qrV,sqrt(weight)*y)/sqrt(weight)
  shift <- uniroot(function(t)sum(weight*pmax(0,t+e-m^2*y))-t,c(0,10),tol=1e-13)$root
  error <- pmax(-m^2*y,-e-shift)
  c(shift=shift,raw=sum(weight*e^2),projected=sum(weight*error^2))
}
tab <- t(vapply(c(16,32,64,128,256),population,numeric(3)))
target <- c(tau,raw,projected)
print(rbind(tab,limit=target))
stopifnot(tau>0,projected<raw,all(abs(tab[5,]/target-1)<.04))
cat("Nonlocal projection check passed.\n")
