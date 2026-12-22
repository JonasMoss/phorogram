# Source spline_knots.R and sobolev_select.R first.
# The additional grids have up to n cells. Compute only the inverse Gram
# bands touched by the local basis. The original small search is unchanged.
sobolev_inverse_bands <- function(diagonal,off,second){
  p <- length(diagonal)
  stopifnot(p>=2L,length(off)==p-1L,length(second)==p-2L)
  # LDL' factorization. Pad the outer edge with zeros.
  l <- c(off,0)
  u <- c(second,0,0)
  for(i in seq_len(p-1L)){
    l[i] <- l[i]/diagonal[i]
    diagonal[i+1L] <- diagonal[i+1L]-l[i]^2*diagonal[i]
    if(i+2L<=p){
      u[i] <- u[i]/diagonal[i]
      diagonal[i+2L] <- diagonal[i+2L]-u[i]^2*diagonal[i]
      l[i+1L] <- l[i+1L]-l[i]*u[i]*diagonal[i]
    }
  }
  stopifnot(all(diagonal>0))
  d <- c(1/diagonal,0)
  e <- g <- numeric(p)
  for(i in (p-1L):1L){
    e[i] <- -l[i]*d[i+1L]-u[i]*e[i+1L]
    g[i] <- -l[i]*e[i+1L]-u[i]*d[i+2L]
    d[i] <- d[i]-l[i]*e[i]-u[i]*g[i]
  }
  list(d=d,e=e,g=g)
}

sobolev_fine_score <- function(x,t,family){
  if(family=="histogram")return(sobolev_score(x,t,family))
  n <- length(x)
  m <- length(t)-1L
  h <- diff(t)
  knots <- spline_coord(t,family)
  z <- spline_coord(x,family)
  j <- findInterval(z,knots,all.inside=TRUE)
  v <- (z-knots[j])/diff(knots)[j]
  if(family=="quadratic"){
    # Active open B-splines L,M,R and their six integrated products.
    l <- h/(h+c(0,h[-m]))
    r <- h/(h+c(h[-1],0))
    L <- l[j]*(1-v)^2
    R <- r[j]*v^2
    M <- 1-L-R
    ll <- l^2/5
    rr <- r^2/5
    lr <- l*r/30
    lm <- l/3-ll-lr
    mr <- r/3-rr-lr
    mm <- 1-2*(l+r)/3+ll+rr+2*lr
    diagG <- c(h*ll,0,0)+c(0,h*mm,0)+c(0,0,h*rr)
    offG <- c(h*lm,0)+c(0,h*mr)
    second <- h*lr
  }else{
    L <- 1-v
    M <- v
    R <- numeric(n)
    a <- spline_moments(h,family)
    diagG <- c(h-2*a$first+a$second,0)+c(0,a$second)
    offG <- a$first-a$second
    second <- numeric(m-1L)
  }
  sums <- rowsum(cbind(L,M,R),j,reorder=FALSE)
  i <- as.integer(rownames(sums))
  rhs <- numeric(length(diagG))
  rhs[i] <- sums[,1]/n
  rhs[i+1L] <- rhs[i+1L]+sums[,2]/n
  if(family=="quadratic"){
    rhs[i+2L] <- rhs[i+2L]+sums[,3]/n
    co <- spline_solve2(diagG,offG,second,rhs)
  }else co <- spline_solve(diagG,offG,rhs)
  H <- sobolev_inverse_bands(diagG,offG,second)
  K <- L^2*H$d[j]+M^2*H$d[j+1L]+2*L*M*H$e[j]
  if(family=="quadratic")
    K <- K+R^2*H$d[j+2L]+2*R*(M*H$e[j+1L]+L*H$g[j])
  -sum(co*rhs)+2*mean(K)/n
}

sobolev_adapt <- function(x,family=c("linear","exponential","quadratic","histogram")){
  family <- match.arg(family)
  n <- length(x)
  s <- switch(family,histogram=1L,linear=2L,exponential=2L,quadratic=3L)
  r <- n^(1/(2*s+1))
  L <- max(2L,ceiling((1+log(n))^(1/6)))
  base <- sobolev_select(x,family)
  k <- 2^(0:floor(log2(n)))
  k <- k[k>r*L]
  scores <- vapply(k,function(m)sobolev_fine_score(x,(0:m)/m,family),0)
  best <- which.min(c(base$selection$score,scores))
  if(best==1L){
    fit <- base
    fit$selection$source <- "block"
  }else{
    m <- k[best-1L]
    fit <- spline_fit(x,family,knots=(0:m)/m)
    fit$selection <- list(counts=m,intensity=m/r,score=scores[best-1L],source="dyadic")
  }
  fit$selection$block <- base$selection
  fit$selection$extra <- data.frame(cells=k,score=scores)
  fit
}
