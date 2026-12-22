# Reference selector for Theorem 4 of ordinary-sobolev.md.
# Source sim/spline_knots.R first. Only fixed-knot fits are used here.
sobolev_grid <- function(counts){
  B <- length(counts)
  c(0,unlist(lapply(seq_len(B),function(j)(j-1+seq_len(counts[j])/counts[j])/B)))
}

sobolev_score <- function(x,t,family){
  n <- length(x)
  m <- length(t)-1L
  if(family=="histogram"){
    N <- tabulate(findInterval(x,t,left.open=TRUE,all.inside=TRUE),m)
    return(sum((2*N-N^2)/diff(t))/n^2)
  }
  s <- if(family=="quadratic")3L else 2L
  knots <- c(rep(0,s-1L),spline_coord(t,family),rep(1,s-1L))
  design <- function(z)splines::splineDesign(knots,spline_coord(z,family),ord=s)
  h <- diff(t)
  if(family=="exponential"){
    a <- spline_moments(h,family)
    G <- diag(c(h-2*a$first+a$second,0)+c(0,a$second))
    G[cbind(1:m,1:m+1)] <- G[cbind(1:m+1,1:m)] <- a$first-a$second
  }else{
    # Three nodes integrate products of quadratics exactly.
    z <- as.vector(t[1:m]+outer(h,.5+c(-1,0,1)*sqrt(.15)))
    w <- as.vector(outer(h,c(5,8,5)/18))
    U <- design(z)
    G <- crossprod(U,w*U)
  }
  inv <- chol2inv(chol(G))
  X <- design(x)
  b <- colMeans(X)
  -sum(b*drop(inv%*%b))+2*sum(inv*crossprod(X))/n^2
}

sobolev_select <- function(x,family=c("linear","exponential","quadratic","histogram"),
                           smoothness=NULL){
  family <- match.arg(family)
  n <- length(x)
  stopifnot(is.numeric(x),n>=3,all(is.finite(x)),all(x>=0 & x<=1))
  s <- switch(family,histogram=1L,linear=2L,exponential=2L,quadratic=3L)
  if(is.null(smoothness))smoothness <- s
  stopifnot(is.numeric(smoothness),length(smoothness)==1L,
            is.finite(smoothness),smoothness>0)
  r <- n^(1/(2*min(smoothness,s)+1))
  L <- max(2L,ceiling((1+log(n))^(1/6)))
  B <- min(ceiling(sqrt(1+log(n))),floor(sqrt(r)))
  options <- unique(ceiling(r*seq_len(L^2)/(B*L)))
  if(family=="histogram"){
    # The objective is additive by block. Score every block for each
    # resolution in a single tabulation, using the same right-closed bins.
    z <- vapply(options,function(k){
      t <- sobolev_grid(rep(k,B))
      N <- tabulate(findInterval(x,t,left.open=TRUE,all.inside=TRUE),k*B)
      colSums(matrix((2*N-N^2)/diff(t),k,B))/n^2
    },numeric(B))
    z <- matrix(z,nrow=B)
    choice <- apply(z,1,which.min)
    counts <- options[choice]
    score <- sum(z[cbind(seq_len(B),choice)])
  }else{
    candidates <- as.matrix(expand.grid(rep(list(options),B)))
    values <- apply(candidates,1,function(k)sobolev_score(x,sobolev_grid(k),family))
    best <- which.min(values)
    counts <- unname(candidates[best,])
    score <- values[best]
  }
  fit <- spline_fit(x,family,knots=sobolev_grid(counts))
  fit$selection <- list(counts=counts,intensity=B*counts/r,score=score,
                        options=options,grids=length(options)^B)
  fit
}
