source("sim/quarter_hist.R")
source("sim/spline_knots.R")
# Enumerate all count vectors on eight subcells and the exterior.
n <- 6
cnt <- t(combn(n+8,8,function(ix)diff(c(0,ix,n+9))-1))
stopifnot(all(rowSums(cnt)==n))
sgn <- c(1,-1,-1,1)
t <- n-cnt[,9]
d <- drop(cnt[,1:8]%*%c(-sgn,sgn))
for(coeff in list(c(1,0,0),c(1,.5,-.4),c(1,2*sqrt(3),3),c(.01,-.1,1))){
  # H=1, coordinate v=2x, window mass 0.65.
  a <- coeff*.65/(coeff[1]+coeff[3]/3)
  v <- seq(-1,1,length.out=9)
  pr <- diff((a[1]*v+a[2]*v^2/2+a[3]*v^3/3)/2)
  P <- apply(cnt,1,dmultinom,prob=c(pr,.35))
  beta <- a[2]/(2*.65)
  gamma <- beta/4
  target <- 8*a[3]
  coarse <- 32*drop(cnt[,1:8]%*%rep(sgn,each=2))/n
  left <- 256*drop(cnt[,1:4]%*%sgn)/n
  right <- 256*drop(cnt[,5:8]%*%sgn)/n
  diffLoss <- ((left-target)^2+(right-target)^2)/2-(coarse-target)^2
  expected <- (32/n)^2*(15*t+16*d^2+(16*beta^2-gamma^2)*(d^2-t))
  err <- rowsum(cbind(P*(diffLoss-expected),P),100*t+abs(d))
  stopifnot(max(abs(err[,1])/err[,2])<1e-8)
}
for(t in 1:150)for(A in c(1,17,117,1021)){
  j <- 0:t
  d <- 2*j-t
  n <- 250
  flag <- quarter_budget(j,t-j,n,A,order=2)
  old <- 16*(n+1)*d^2>(47*n-15)*t
  w <- (195+1789*d^2/t)*dbinom(j,t,.5)
  stopifnot(all(flag==rev(flag)),all(!flag|old),A*sum(w[flag])<=sum(w[old])+1e-9)
  if(any(old & !flag)){
    nxt <- max(abs(d[old & !flag]))
    stopifnot(A*sum(w[abs(d)>=nxt])>=sum(w[old])-1e-9)
  }
}
cat("Eight-count conditional loss and budget checks passed.\n")

set.seed(433)
for(warp in c("linear","exponential")){
  for(n in c(3,29,300,3000))for(repeat_id in 1:8){
    x <- if(repeat_id==1)c(0,1,rep(.25,n-2)) else rbeta(n,.75,3)
    fit <- spline_fit(x,warp)
    # Independent quadrature for mass on every projected interval.
    integral <- sum(vapply(seq_len(length(fit$t)-1),function(i)
      integrate(function(v)spline_density(fit,v),fit$t[i],fit$t[i+1],abs.tol=1e-11)$value,0))
    stopifnot(abs(integral-1)<1e-8,min(fit$y)>=0,all(spline_density(fit,c(-1,2))==0))
    # Direct quadrature for Gram matrix, independent dense least squares.
    t <- fit$raw_t
    knots <- spline_coord(t,warp)
    J <- length(t)
    hat <- function(u,i)approx(knots,as.numeric(seq_len(J)==i),spline_coord(u,warp),rule=2)$y
    G <- matrix(0,J,J)
    for(i in seq_len(J-1))for(j in i:(i+1))for(k in i:(i+1)){
      G[j,k] <- G[j,k]+integrate(function(u)hat(u,j)*hat(u,k),t[i],t[i+1],abs.tol=1e-12)$value
    }
    beta <- solve(G,vapply(seq_len(J),function(j)mean(hat(x,j)),0))
    stopifnot(max(abs(beta-fit$raw_y))<1e-8)
  }
  cat(warp,"mass, projection and dense Gram checks passed.\n")
}
# Independent bias check on a uniform coordinate grid. Target 1+y^2
# (normalization immaterial) has coordinate curvature 2.
for(warp in c("linear","exponential")){
  calc <- function(m){
    v <- (0:m)/m
    t <- spline_inverse(v,warp)
    z <- spline_moments(diff(t),warp)
    rhs <- numeric(m+1)
    for(i in seq_len(m))for(j in i:(i+1)){
      rhs[j] <- rhs[j]+integrate(function(x){
        y <- spline_coord(x,warp)
        (1+y^2)*(1-abs(y-v[j])*m)
      },t[i],t[i+1],abs.tol=1e-13)$value
    }
    beta <- spline_solve(c(diff(t)-2*z$first+z$second,0)+c(0,z$second),z$first-z$second,rhs)
    m^4*sum(vapply(seq_len(m),function(i)integrate(function(x){
      y <- spline_coord(x,warp)
      (1+y^2-beta[i]-(beta[i+1]-beta[i])*(y-v[i])*m)^2
    },t[i],t[i+1],abs.tol=1e-14)$value,0))
  }
  v <- vapply(c(8,32,128),calc,0)
  cat(warp,"scaled bias divided by 4/720:",v*180,"\n")
  stopifnot(abs(v[3]*180-1)<1e-4)
}
