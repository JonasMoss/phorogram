# Local coordinate u runs inward from each endpoint, from 0 to 1.
# Least squares on the boundary cell in the basis 1, u-1/2.
edge_fit <- function(u,L,h,base) {
  r <- length(u)
  flat <- list(q=base,contrast=0)
  if(r<2) return(flat)
  d <- mean(u)-.5
  if(abs(d)*sqrt(12*r)<2) return(flat)
  c <- max(-1,min(1,6*d))
  # f(u) = F * (1-c+2*c*u). Compute cell-average intensity.
  F <- r/(L*h)
  avg <- (F*(2*c/h)^2/6)^(1/3)*3*((1+c)^(2/3)-(1-c)^(2/3))/(4*c)
  if(avg<=base) return(flat)
  list(q=avg,contrast=c)
}

edge_inverse <- function(p,c) {
  if(c==0) return(p)
  a <- 1-c
  ((a^(2/3)*(1-p)+(1+c)^(2/3)*p)^(3/2)-a)/(2*c)
}

boundary_hist <- function(x,base=balanced_hist(x,TRUE),fixed=FALSE,full=FALSE) {
  if(length(base$y)==1) return(base)
  n <- length(x); L <- if(full) n else floor(n/5); train <- x[seq_len(L)]
  q <- base$q; K <- length(q); h <- 1/K
  left <- edge_fit(train[train<=h]/h,L,h,q[1])
  right <- edge_fit((1-train[train>1-h])/h,L,h,q[K])
  if(left$contrast==0 && right$contrast==0) return(base)
  q[c(1,K)] <- c(left$q,right$q)
  m <- if(fixed) length(base$y) else max(1,round(n^(1/3)*mean(q)))
  t <- approx(c(0,cumsum(q))/sum(q),grid(K),grid(m),rule=2)$y
  i <- t<h; j <- t>1-h
  t[i] <- h*edge_inverse(t[i]/h,left$contrast)
  t[j] <- 1-h*edge_inverse((1-t[j])/h,right$contrast)
  t[c(1,m+1)] <- c(0,1)
  c(hist_fit(x,t),list(q=q,contrast=c(left$contrast,right$contrast)))
}

# Mix the normalized intensity with uniform, preserving the bin count.
shrink_hist <- function(x,fit,lambda=200/(200+length(x))){
  stopifnot(lambda>=0,lambda<=1)
  m <- length(fit$y)
  if(lambda==0 || m==1) return(fit)
  if(lambda==1) return(hist_fit(x,grid(m)))
  q <- fit$q
  K <- length(q); h <- 1/K
  a <- (1-lambda)*q/mean(q)
  t <- approx(c(0,cumsum(a+lambda))/K,grid(K),grid(m),rule=2)$y
  # Inside a linear boundary cell, invert the mixture CDF by bisection.
  invert <- function(p,c,w){
    if(!length(p) || c==0) return(p)
    lo <- p*0; hi <- lo+1
    for(step in 1:40){
      u <- (lo+hi)/2
      G <- ((1-c+2*c*u)^(2/3)-(1-c)^(2/3))/((1+c)^(2/3)-(1-c)^(2/3))
      below <- w*G+lambda*u < (w+lambda)*p
      lo[below] <- u[below]; hi[!below] <- u[!below]
    }
    (lo+hi)/2
  }
  if(!is.null(fit$contrast)){
    i <- t<h; j <- t>1-h
    t[i] <- h*invert(t[i]/h,fit$contrast[1],a[1])
    t[j] <- 1-h*invert((1-t[j])/h,fit$contrast[2],a[K])
  }
  t[c(1,m+1)] <- c(0,1)
  hist_fit(x,t)
}

# Main estimator. Keep C = 1 fixed for benchmark comparisons.
bin_scale_hist <- function(x,C=1){
  stopifnot(length(C)==1,is.finite(C),C>0,length(x)>0,all(is.finite(x)),all(x>=0 & x<=1))
  b <- balanced_hist(x,reuse=TRUE,screen=FALSE,full=TRUE,eta=min(1,C*length(x)^(-1/6)))
  boundary_hist(x,b,full=TRUE)
}
