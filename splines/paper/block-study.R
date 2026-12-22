# From the project root, Rscript --vanilla paper/block-study.R
source("sim/spline_knots.R")
block_grid <- function(x,s) {
  n <- length(x)
  stopifnot(s %in% 1:3,n>=3,all(is.finite(x)),all(x>=0 & x<=1))
  B <- ceiling(n^(1/(2*s+3)))
  r <- n^(1/(2*s+1))
  L <- log(exp(1)*n)
  d <- 1/(B*(s+1))
  Y <- matrix(tabulate(pmax(1,ceiling(x*(B*(s+1)))),B*(s+1)),s+1)/(n*d)
  height <- colMeans(Y)
  stencil <- (-1)^(s-(0:s))*choose(s,0:s)
  deriv <- drop(stencil %*% Y)/d^s
  q <- rep(1/L,B)
  nz <- height>0
  q[nz] <- pmin(L,pmax(1/L,(deriv[nz]^2/(c(6,180,5040)[s]*height[nz]))^(1/(2*s+1))))
  k <- ceiling(r*q/B)
  knots <- c(0,unlist(lapply(seq_len(B),function(i)(i-1+seq_len(k[i])/k[i])/B)))
  stopifnot(all(diff(knots)>0),tail(knots,1)==1)
  knots
}
# For 3x^2 these nodes integrate the squared error exactly on every
# polynomial piece, including pieces created by projection.
loss <- function(x,s,t) {
  fit <- spline_fit(x,c("histogram","linear","quadratic")[s],knots=t)
  h <- diff(fit$t)
  nodes <- c(-sqrt(3/5),0,sqrt(3/5))/2+.5
  u <- as.vector(head(fit$t,-1)+outer(h,nodes))
  val <- spline_density(fit,u)
  wt <- as.vector(outer(h,c(5,8,5)/18))
  stopifnot(min(val)>-1e-10,abs(sum(wt*val)-1)<1e-7)
  sum(wt*(val-3*u^2)^2)
}
study <- function(n,s) {
  r <- n^(1/(2*s+1))
  mass <- if(s==1) 2^(1/3) else 15^(-1/5)*5/3
  constant <- if(s==1) 1.5*mass else 1.25*3*15^(-1/5)*5/13
  m0 <- max(1,round(mass*r))
  oracle <- (0:m0/m0)^(if(s==1) 1 else 5/3)
  set.seed(82631+n)
  do.call(rbind,lapply(1:400,function(i) {
    x <- runif(n)^(1/3)
    t <- block_grid(x,s)
    m <- length(t)-1
    v <- c(block=loss(x,s,t),equal=loss(x,s,0:m/m),population=loss(x,s,oracle))
    data.frame(s=s,n=n,rep=i,m=m,m0=m0,constant=constant,
               as.list(v*r^(2*s)/constant))
  }))
}
z <- do.call(rbind,lapply(1:2,function(s)do.call(rbind,lapply(10^(2:5),study,s=s))))
write.csv(z,"paper/block-draws.csv",row.names=FALSE)
print(aggregate(cbind(m,m0,constant,block,equal,population)~s+n,z,mean))
print(aggregate(cbind(block,equal,population)~s+n,z,function(x)sd(x)/sqrt(length(x))))
