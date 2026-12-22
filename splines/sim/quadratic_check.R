source("sim/quarter_hist.R")
source("sim/spline_knots.R")
# Extreme cubic and its numerical weight.
poly <- function(t)1365/32+786177/8192*t+261891/8192*t^2-16787841/1048576*t^3-5592363/1048576*t^4
tau <- uniroot(poly,c(1,4),tol=1e-14)$root
L <- (64*(.5+tau+tau^2/4)^2-((1+2*tau)/16+127*tau^2/2048)^2)/(1+2*tau/3+tau^2/3)^2
stopifnot(abs(L-59.02795704289747)<1e-12)
# All 4-observation count vectors with a seventeenth outside category.
n <- 4
cnt <- t(combn(n+16,16,function(ix)diff(c(0,ix,n+17))-1))
t <- n-cnt[,17]
w <- c(-1,1,1,-1,1,-1,-1,1)
D <- drop(cnt[,1:16]%*%c(-w,w))
coarse <- drop(cnt[,1:16]%*%rep(w,each=2))
left <- 16*drop(cnt[,1:8]%*%w)
right <- 16*drop(cnt[,9:16]%*%w)
for(a in list(c(1,0,0,0),c(1,-.3,.2,.4),c(1,1+2*tau,tau^2+2*tau,tau^2),c(1,-3,3,-1))){
  a <- a/(a[1]+a[3]/3)
  v <- seq(-1,1,length.out=17)
  pr <- diff((a[1]*v+a[2]*v^2/2+a[3]*v^3/3+a[4]*v^4/4)/2)
  P <- apply(cnt,1,dmultinom,prob=c(.7*pr,.3))
  beta <- a[2]/2+a[4]/4
  gamma <- a[2]/16+a[4]*127/2048
  stopifnot(abs(sum(pr*rep(c(-1,1),8))-gamma)<1e-12)
  target <- .7*48*a[4]*n/512
  delta <- ((left-target)^2+(right-target)^2)/2-(coarse-target)^2
  expected <- 63*t+64*D^2+(64*beta^2-gamma^2)*(D^2-t)
  err <- rowsum(cbind(P*(delta-expected),P),100*t+abs(D))
  stopifnot(max(abs(err[,1])/err[,2])<1e-9)
}
for(t in 1:200)for(A in c(1,17,179,1021)){
  j <- 0:t
  d <- 2*j-t
  n <- 250
  flag <- quarter_budget(j,t-j,n,A,order=3)
  old <- 64*(n+1)*d^2>(191*n-63)*t
  w <- (63-L+(64+L)*d^2/t)*dbinom(j,t,.5)
  stopifnot(all(flag==rev(flag)),all(!flag|old),A*sum(w[flag])<=sum(w[old])+1e-9)
  if(any(old & !flag)){
    nxt <- max(abs(d[old & !flag]))
    stopifnot(A*sum(w[abs(d)>=nxt])>=sum(w[old])-1e-9)
  }
}
cat("Sixteen-cell conditional loss and budget checks passed.\n")

design <- function(t,x)splines::splineDesign(c(0,0,t,1,1),x,ord=3)
gauss <- function(t){
  h <- diff(t)
  list(x=as.vector(t[-length(t)]+outer(h,.5+c(-1,0,1)*sqrt(.15))),
       w=as.vector(outer(h,c(5,8,5)/18)))
}
set.seed(981)
for(n in c(3,17,300,5000))for(k in 1:12){
  x <- switch(as.character(k),"1"=c(0,1,rep(.25,n-2)),"2"=rep(0,n),"3"=rep(1,n),rbeta(n,.8,3))
  fit <- spline_fit(x,"quadratic",if(k==4)c(0,1) else if(k==5)c(0,.001,.55,.92,1) else NULL)
  t <- fit$raw_t
  z <- gauss(t)
  X <- design(t,z$x)
  beta <- solve(crossprod(X,z$w*X),colMeans(design(t,x)))
  zz <- gauss(fit$t)
  obs <- spline_density(fit,zz$x)
  stopifnot(max(abs(fit$coef-beta))<1e-8, min(obs)>=0,
            max(abs(obs-pmax(0,design(t,zz$x)%*%beta-fit$lambda)))<1e-8,
            abs(sum(zz$w*obs)-1)<1e-9)
  if(length(t)>2){
    p <- fit$power
    stopifnot(max(abs(head((p[,2]+2*p[,3])/diff(t),-1)-tail(p[,2]/diff(t),-1)))<1e-7)
  }
  hist <- spline_fit(x,"histogram")
  stopifnot(abs(sum(hist$y*diff(hist$t))-1)<1e-12)
}
cat("Quadratic mass, C1 continuity, dense B-spline comparison and histogram mass passed.\n")
# Use four-point quadrature for degree-six squared cubic error.
bias <- function(m){
  t <- (0:m)/m
  a <- sqrt((3+c(2,-2)*sqrt(6/5))/7)
  b <- (18+c(-1,1)*sqrt(30))/72
  x <- as.vector(outer(0:(m-1),.5+c(-a,a)/2,"+"))/m
  w <- rep(c(b,b),each=m)/m
  stopifnot(abs(sum(w)-1)<1e-12)
  X <- design(t,x)
  beta <- solve(crossprod(X,w*X),crossprod(X,w*x^3))
  sum(w*(x^3-X%*%beta)^2)*m^6*30240/36
}
b <- vapply(c(16,64,256),bias,0)
cat("Scaled cubic squared bias divided by 36/30240:",b,"\n")
stopifnot(all(diff(abs(1-b))<0),abs(1-b[3])<.02)
