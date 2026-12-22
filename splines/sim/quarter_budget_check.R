source("sim/quarter_hist.R")
# Compare the computed decision to an exhaustive binomial tail and
# verify the least restrictive admissible rule for all admissible slopes.
for(n in c(3,8,20,100,3125,10000))for(A in c(1,2,47,271,1000)){
  for(t in unique(c(1:min(n,50),round(n/2),n))){
    j <- 0:t
    d <- 2*j-t
    p <- dbinom(j,t,.5)
    base <- 4*(n+1)*d^2>(11*n-3)*t
    sel <- quarter_budget(j,t-j,n,A)
    stopifnot(all(!sel|base),all(sel==rev(sel)),A!=1||all(sel==base))
    for(s in c(0,.125,.25)){
      W <- p*(3+4*d^2/t+15*s^2*(d^2/t-1))
      stopifnot(A*sum(W[sel])<=sum(W[base])+1e-10)
      if(s==.25 && any(base & !sel)){
        nextD <- max(abs(d[base & !sel]))
        stopifnot(A*sum(W[abs(d)>=nextD])>sum(W[base])-1e-10)
      }
    }
  }
}
# Direct integration over all quarter counts on H=1 with window mass p.
# Check actual (data-selected) derivative loss, averaging over both signs.
for(n in c(5,10,17))for(s in c(-.25,0,.1,.25)){
  p <- .6
  slope <- 8*s*p
  prob <- diff(p*(-2:2)/4+slope*((-2:2)/4)^2/2)
  a <- as.matrix(expand.grid(rep(list(0:n),4)))
  a <- a[rowSums(a)<=n,,drop=FALSE]
  t <- rowSums(a)
  pr <- apply(cbind(a,n-t),1,dmultinom,prob=c(prob,1-p))
  mid <- a[,2]+a[,3]
  d <- 2*mid-t
  coarse <- 4*(a[,3]+a[,4]-a[,1]-a[,2])/n
  left <- 16*(a[,2]-a[,1])/n
  right <- 16*(a[,4]-a[,3])/n
  loss <- ((left-slope)^2+(right-slope)^2)/2-(coarse-slope)^2
  expected <- 16/n^2*(3*t+4*d^2+15*s^2*(d^2-t))
  bycount <- rowsum(cbind(pr*(loss-expected),pr),t*100+abs(d))
  stopifnot(max(abs(bycount[,1])/bycount[,2])<1e-9)
}
stopifnot(!quarter_budget(0,0,10,2))
cat("Selected slope-loss identity and conditional budget checks passed.\n")
# Exact expected flag count under uniformity on [0,1]. No independence needed.
n <- 3125
b <- c(40,80,160)
A <- sum(b-3)
t <- 0:n
cut <- function(type){
  lo <- floor(t/2)
  hi <- t+1
  while(any(hi-lo>1)){
    j <- floor((hi+lo)/2)
    keep <- switch(type,
      budget=quarter_budget(j,t-j,n,A),
      binomial=2*pbinom(t-j,t,.5)<=.05/A,
      risk=4*(2*j-t)^2>11*t)
    lo <- ifelse(keep,lo,j)
    hi <- ifelse(keep,j,hi)
  }
  hi
}
for(type in c("risk","binomial","budget")){
  k <- cut(type)
  prob <- 2*pbinom(t-k,t,.5)
  hits <- sapply(b,function(m)sum(dbinom(t,n,4/m)*prob)*(m-3))
  cat(type, "expected flags",sum(hits),"\n")
  if(type=="budget")print(data.frame(T=t,M=ifelse(k<=t,k,NA),threshold=ifelse(k<=t,(2*k-t)^2/pmax(t,1),Inf),prob)[t %in% c(10,20,50,100,200,500,1000,3000),])
}
G <- function(u)224*pnorm(-sqrt(u))+158*sqrt(u)*dnorm(sqrt(u))
cat("Large-count cutoff",uniroot(function(x)G(x)-G(11/4)/A,c(11/4,90),tol=1e-12)$root,
    "asymptotic constant",2*log(158/(sqrt(pi)*G(11/4))),"\n")
