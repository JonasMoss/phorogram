# Research prototype on [0,1]. Source sim/quarter_hist.R first.
# Projection uses dx, including when the pieces are linear in 1-exp(-x).
spline_coord <- function(x,warp){
  if(warp=="exponential")expm1(-x)/expm1(-1) else x
}
spline_inverse <- function(y,warp){
  if(warp=="exponential")-log1p(y*expm1(-1)) else y
}
spline_jac <- function(y,warp){
  if(warp=="exponential")-1/expm1(-1)-y else rep(1,length(y))
}
spline_signs <- function(s){
  w <- 1
  for(i in seq_len(s))w <- c(-w,w)
  w
}

# All families use the same count tree, scan, intensity and quantile rule.
spline_pilot <- function(y,warp,pilot_mode=c("aligned","sliding")){
  pilot_mode <- match.arg(pilot_mode)
  s <- switch(warp,histogram=1L,linear=2L,exponential=2L,quadratic=3L,stop("Unknown family"))
  n <- length(y)
  B <- max(1,round(n^(1/(2*s+3))))
  w <- spline_signs(s)
  d <- 2^(s*(s+3)/2)
  k <- length(w)
  scale <- c(1L,2L,4L,8L)
  ncell <- k*B*scale
  counts <- vector("list",4)
  counts[[4]] <- as.numeric(tabulate(pmax(1,ceiling(y*ncell[4])),ncell[4]))
  for(i in 3:1)counts[[i]] <- colSums(matrix(counts[[i+1]],2))
  lev <- rep(1L,B)
  scans <- sum(ncell[-1]-(2*k-1))
  hits <- integer(3)
  groups <- split(0:(2*k-1),c(-w,w))
  for(i in 2:4){
    z <- counts[[i]]
    u <- seq_len(ncell[i]-2*k+1)
    group_sum <- function(offsets)Reduce("+",lapply(offsets,function(j)z[u+j]))
    h <- u[quarter_budget(group_sum(groups[[2]]),group_sum(groups[[1]]),n,scans,order=s)]
    hits[i-1] <- length(h)
    if(length(h)){
      touched <- unique(as.vector(outer(h-1,0:(2*k-1),"+")) %/% (k*scale[i])+1)
      lev[touched] <- i
    }
  }
  eps <- 1/log(exp(1)*n)
  sliding <- pilot_mode=="sliding"
  fine <- if(sliding)k else 1L
  q <- numeric(8*B*fine)
  for(i in unique(lev)){
    b <- scale[i]*B
    z <- counts[[i]]*spline_jac((seq_len(k*b)-.5)/(k*b),warp)
    if(sliding){
      # All offsets, then average squared derivatives over windows
      # containing each subcell. A prefix sum handles the end cells.
      start <- seq_len(k*b-k+1L)
      z <- matrix(z[outer(0:(k-1),start,"+")],k)
      cell <- seq_len(k*b)
      lo <- pmax(0,cell-k)
      hi <- pmin(length(start),cell)
      pool <- function(v){
        cs <- c(0,cumsum(v))
        (cs[hi+1]-cs[lo+1])/(hi-lo)
      }
    }else z <- matrix(z,k)
    F <- colSums(z)*b/n
    D <- d*b^(s+1)*colSums(z*w)/n
    energy <- D^2
    if(sliding){
      F <- pool(F)
      energy <- pool(energy)
    }
    a <- spline_jac((seq_len(b*fine)-.5)/(b*fine),warp)
    v <- (energy/(c(6,180,5040)[s]*(F+eps)*a))^(1/(2*s+1))
    use <- rep(lev==i,each=8*fine)
    q[use] <- rep(pmin(1/eps,pmax(eps,v)),each=8/scale[i])[use]
  }
  m <- max(1,round(n^(1/(2*s+1))*mean(q)))
  yk <- approx(c(0,cumsum(q))/sum(q),(0:length(q))/length(q),(0:m)/m,rule=2)$y
  yk[c(1,m+1)] <- c(0,1)
  list(knots=yk,multiplier=scale[lev],hits=hits,intensity=q,order=s)
}

# Integrals of the right hat and its square in x. Use series on short cells.
spline_moments <- function(h,warp){
  if(warp=="linear")return(list(first=h/2,second=h/3))
  d <- -expm1(-h)
  a <- h/d-1
  b <- a/d-.5
  small <- h<.01
  u <- h[small]
  a[small] <- u/2+u^2/12-u^4/720+u^6/30240
  b[small] <- a[small]/d[small]-.5
  list(first=a,second=b)
}
spline_solve <- function(diag,off,rhs){
  m <- length(off)
  for(i in seq_len(m)){
    k <- off[i]/diag[i]
    diag[i+1] <- diag[i+1]-k*off[i]
    rhs[i+1] <- rhs[i+1]-k*rhs[i]
  }
  rhs[m+1] <- rhs[m+1]/diag[m+1]
  for(i in m:1)rhs[i] <- (rhs[i]-off[i]*rhs[i+1])/diag[i]
  rhs
}
# Symmetric positive definite pentadiagonal solve by elimination.
spline_solve2 <- function(diag,off,second,rhs){
  m <- length(second)
  for(i in seq_len(m)){
    j <- i+1
    k <- i+2
    u <- off[i]/diag[i]
    v <- second[i]/diag[i]
    diag[j] <- diag[j]-u*off[i]
    diag[k] <- diag[k]-v*second[i]
    off[j] <- off[j]-u*second[i]
    rhs[j] <- rhs[j]-u*rhs[i]
    rhs[k] <- rhs[k]-v*rhs[i]
  }
  rhs[(m+1):(m+2)] <- spline_solve(diag[(m+1):(m+2)],off[m+1],rhs[(m+1):(m+2)])
  for(i in m:1)rhs[i] <- (rhs[i]-off[i]*rhs[i+1]-second[i]*rhs[i+2])/diag[i]
  rhs
}

# Power coefficients in local cell coordinates. Split at all real roots
# inside a cell and use Simpson's identity on each polynomial piece.
quadratic_clip <- function(p,t,lambda,full=FALSE){
  a <- p[,1]-lambda
  b <- p[,2]
  c2 <- p[,3]
  disc <- b^2-4*a*c2
  j <- which(disc>0)
  q <- -(b[j]+ifelse(b[j]<0,-1,1)*sqrt(disc[j]))/2
  roots <- c(q/c2[j],a[j]/q)
  id <- rep(j,2)
  keep <- which(roots>0 & roots<1)
  v <- c(numeric(length(a)),roots[keep])
  i <- c(seq_along(a),id[keep])
  if(length(keep)){
    o <- order(i,v)
    v <- v[o]
    i <- i[o]
  }
  end <- c(v[-1],0)
  end[end==0] <- 1
  value <- function(x)pmax(0,a[i]+x*(b[i]+x*c2[i]))
  h <- diff(t)[i]
  mass <- sum(h*(end-v)*(value(v)+4*value((v+end)/2)+value(end)))/6
  if(!full)return(mass)
  list(mass=mass,t=unique(c(t[i]+h*v,1)))
}

quadratic_eval <- function(t,p,x){
  j <- findInterval(x,t,all.inside=TRUE)
  v <- (x-t[j])/diff(t)[j]
  p[j,1]+v*(p[j,2]+v*p[j,3])
}

quadratic_fit <- function(t,h,j,v,pilot){
  # Active B-splines on span i are L=l*(1-v)^2, M=1-L-R, R=r*v^2.
  m <- length(h)
  l <- h/(h+c(0,h[-m]))
  r <- h/(h+c(h[-1],0))
  ll <- l^2/5
  rr <- r^2/5
  lr <- l*r/30
  lm <- l/3-ll-lr
  rm <- r/3-rr-lr
  mm <- 1-2*(l+r)/3+ll+rr+2*lr
  assemble <- function(a,b,c0)c(a,0,0)+c(0,b,0)+c(0,0,c0)
  totals <- rowsum(cbind((1-v)^2,v^2),j,reorder=FALSE)
  idx <- as.integer(rownames(totals))
  L <- R <- numeric(m)
  L[idx] <- totals[,1]*l[idx]
  R[idx] <- totals[,2]*r[idx]
  rhs <- assemble(L,tabulate(j,m)-L-R,R)/length(v)
  co <- spline_solve2(assemble(h*ll,h*mm,h*rr),c(h*lm,0)+c(0,h*rm),h*lr,rhs)
  i <- seq_len(m)
  dl <- l*(co[i]-co[i+1])
  dr <- r*(co[i+2]-co[i+1])
  p <- cbind(co[i+1]+dl,-2*dl,dl+dr)
  mass <- function(lambda)quadratic_clip(p,t,lambda)-1
  lambda <- if(min(co)>=0 || mass(0)<=0)0 else uniroot(mass,c(0,max(co)),tol=1e-12)$root
  fit <- quadratic_clip(p,t,lambda,TRUE)
  stopifnot(abs(fit$mass-1)<1e-8)
  list(t=fit$t,y=pmax(0,quadratic_eval(t,p,fit$t)-lambda),warp="quadratic",
       raw_t=t,raw_y=quadratic_eval(t,p,t),coef=co,power=p,lambda=lambda,pilot=pilot)
}

spline_fit <- function(x,warp=c("linear","exponential","quadratic","histogram"),knots=NULL,
                       pilot_mode=c("aligned","sliding")){
  warp <- match.arg(warp)
  stopifnot(is.numeric(x),length(x)>=3,all(is.finite(x)),all(x>=0 & x<=1))
  y <- spline_coord(x,warp)
  pilot <- NULL
  if(is.null(knots)){
    pilot <- spline_pilot(y,warp,match.arg(pilot_mode))
    t <- pilot$knots
  }else{
    stopifnot(knots[1]==0,tail(knots,1)==1,all(diff(knots)>0))
    t <- spline_coord(knots,warp)
  }
  h <- diff(spline_inverse(t,warp))
  stopifnot(all(h>0))
  m <- length(h)
  if(warp=="histogram"){
    j <- findInterval(y,t,left.open=TRUE,all.inside=TRUE)
    z <- tabulate(j,m)/(length(x)*h)
    return(list(t=t,y=z,warp=warp,raw_t=t,raw_y=z,lambda=0,pilot=pilot))
  }
  j <- findInterval(y,t,all.inside=TRUE)
  v <- (y-t[j])/diff(t)[j]
  if(warp=="quadratic")return(quadratic_fit(t,h,j,v,pilot))
  sums <- rowsum(matrix(v,ncol=1),j,reorder=FALSE)
  right <- numeric(m)
  right[as.integer(rownames(sums))] <- sums[,1]
  rhs <- (c(tabulate(j,m)-right,0)+c(0,right))/length(x)
  moments <- spline_moments(h,warp)
  a <- moments$first
  b <- moments$second
  co <- spline_solve(c(h-2*a+b,0)+c(0,b),a-b,rhs)
  # L2 projection onto densities. Insert exact zero crossings in y.
  clipped <- function(lambda){
    z <- co-lambda
    idx <- which(head(z,-1)*tail(z,-1)<0)
    tt <- t
    if(length(idx)){
      roots <- t[idx]-z[idx]*diff(t)[idx]/diff(z)[idx]
      tt <- sort(unique(c(tt,roots)))
      z <- approx(t,z,tt)$y
    }
    w <- pmax(z,0)
    width <- diff(spline_inverse(tt,warp))
    mass <- sum(width*head(w,-1)+spline_moments(width,warp)$first*diff(w))
    list(mass=mass,knots=tt,heights=w)
  }
  lambda <- if(min(co)>=0 || clipped(0)$mass<=1)0 else
    uniroot(function(l)clipped(l)$mass-1,c(0,max(co)),tol=1e-12)$root
  fit <- clipped(lambda)
  stopifnot(abs(fit$mass-1)<1e-8)
  list(t=spline_inverse(fit$knots,warp),y=fit$heights,warp=warp,
       raw_t=spline_inverse(t,warp),raw_y=co,lambda=lambda,pilot=pilot)
}
spline_density <- function(fit,x){
  ans <- numeric(length(x))
  i <- !is.na(x) & x>=0 & x<=1
  if(any(i))ans[i] <- switch(fit$warp,
    histogram=fit$y[findInterval(x[i],fit$t,left.open=TRUE,all.inside=TRUE)],
    quadratic=pmax(0,quadratic_eval(fit$raw_t,fit$power,x[i])-fit$lambda),
    approx(spline_coord(fit$t,fit$warp),fit$y,spline_coord(x[i],fit$warp),rule=2)$y)
  ans[is.na(x)] <- NA_real_
  ans
}
