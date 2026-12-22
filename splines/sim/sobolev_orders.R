# Polynomial order selector. Source spline_knots.R, sobolev_select.R
# and sobolev_adapt.R first. The first three orders use the existing fits.
# For higher orders store only active B-splines and the nonzero Gram bands.
order_basis <- function(x,m,d){
  z <- m*x
  cell <- pmin(m,floor(z)+1L)
  span <- cell+d-1L
  knots <- c(rep(0,d-1L),0:m,rep(m,d-1L))
  B <- matrix(0,length(x),d)
  B[,1] <- 1
  for(k in seq_len(d-1L)){
    carry <- 0
    for(j in seq_len(k)){
      right <- knots[span+j]-z
      left <- z-knots[span+j-k]
      w <- B[,j]/(right+left)
      B[,j] <- carry+right*w
      carry <- left*w
    }
    B[,k+1] <- carry
  }
  list(cell=cell,B=B)
}

order_gauss <- function(d){
  i <- seq_len(d-1L)
  A <- matrix(0,d,d)
  A[cbind(i,i+1L)] <- i/sqrt(4*i*i-1)
  E <- eigen(A+t(A),symmetric=TRUE)
  list(z=(1+E$values)/2,w=E$vectors[1,]^2)
}

order_system <- function(x,m,d){
  # Gauss rule on each cell, exact for degree 2d-2.
  gl <- order_gauss(d)
  y <- as.vector(outer(gl$z,0:(m-1L),"+"))/m
  Q <- order_basis(y,m,d)$B
  weight <- rep(gl$w/m,m)
  X <- order_basis(x,m,d)
  p <- m+d-1L
  G <- C <- matrix(0,p,d)
  rhs <- numeric(p)
  n <- length(x)
  # C stores the empirical second moments, including both halves.
  tmp <- rowsum(X$B,X$cell,reorder=FALSE)
  groups <- as.integer(rownames(tmp))
  for(i in seq_len(d)){
    ix <- groups+i-1L
    rhs[ix] <- rhs[ix]+tmp[,i]/n
    r <- seq_len(m)+i-1L
    for(j in i:d){
      a <- j-i+1L
      G[r,a] <- G[r,a]+colSums(matrix(weight*Q[,i]*Q[,j],d,m))
      C[ix,a] <- C[ix,a]+(if(i==j)1 else 2)*
        rowsum(X$B[,i]*X$B[,j],X$cell,reorder=FALSE)[,1]/n
    }
  }
  list(G=G,C=C,rhs=rhs)
}

order_fit <- function(x,m,d){
  sys <- order_system(x,m,d)
  G <- sys$G
  co <- sys$rhs
  p <- length(co)
  # Banded LDL' and forward solve.
  for(i in seq_len(p-1L)){
    j <- seq_len(min(d-1L,p-i))
    g <- G[i,1L+j]
    l <- g/G[i,1]
    G[i,1L+j] <- l
    co[i+j] <- co[i+j]-l*co[i]
    for(k in j){
      a <- k:length(j)
      G[i+k,a-k+1L] <- G[i+k,a-k+1L]-l[k]*g[a]
    }
  }
  stopifnot(all(G[,1]>0))
  co <- co/G[,1]
  # Recover just the inverse entries paired with the empirical bands.
  H <- matrix(0,p,d)
  H[,1] <- 1/G[,1]
  for(i in (p-1L):1L){
    j <- seq_len(min(d-1L,p-i))
    l <- G[i,1L+j]
    co[i] <- co[i]-sum(l*co[i+j])
    idx <- i+outer(j,j,pmin)+p*abs(outer(j,j,"-"))
    off <- -drop(matrix(H[as.vector(idx)],length(j))%*%l)
    H[i,1L+j] <- off
    H[i,1] <- H[i,1]-sum(l*off)
  }
  list(score=2*sum(H*sys$C)/length(x)-sum(co*sys$rhs),coef=co,m=m,order=d)
}

order_raw <- function(fit,x){
  b <- order_basis(x,fit$m,fit$order)
  ix <- outer(b$cell,0:(fit$order-1L),"+")
  rowSums(b$B*matrix(fit$coef[ix],nrow=length(x)))
}

order_project <- function(fit){
  # Find interior crossings of each cell polynomial and integrate each
  # positive piece separately. Intended for modest spline orders.
  d <- fit$order
  m <- fit$m
  fit$lambda <- 0
  if(min(fit$coef)>=0)return(fit)
  z <- (1+cos(pi*(seq_len(d)-.5)/d))/2
  y <- as.vector(outer(z,0:(m-1L),"+"))/m
  power <- solve(outer(z,0:(d-1L),"^"),matrix(order_raw(fit,y),d,m))
  mass <- function(lambda){
    a <- power
    a[1,] <- a[1,]-lambda
    sum(vapply(seq_len(m),function(i){
      p <- a[,i]
      roots <- polyroot(p)
      r <- Re(roots[abs(Im(roots))<1e-7])
      v <- sort(c(0,r[r>0 & r<1],1))
      mid <- v[-1]-diff(v)/2
      pos <- drop(outer(mid,0:(d-1L),"^")%*%p)>0
      sum(diff(drop(outer(v,seq_len(d),"^")%*%(p/seq_len(d))))[pos])
    },0))/m
  }
  if(mass(0)>1)
    fit$lambda <- uniroot(function(a)mass(a)-1,c(0,max(fit$coef)),tol=1e-12)$root
  stopifnot(abs(mass(fit$lambda)-1)<1e-7)
  fit
}

sobolev_orders <- function(x,max_order=1L+ceiling(log(log(exp(exp(1))+length(x))))){
  n <- length(x)
  stopifnot(is.numeric(x),n>=3,all(is.finite(x)),all(x>=0 & x<=1),
            length(max_order)==1L,is.finite(max_order),
            max_order>=1,max_order==floor(max_order))
  families <- c("histogram","linear","quadratic")
  scores <- expand.grid(cells=2^(0:floor(log2(n))),order=seq_len(max_order))
  scores$score <- vapply(seq_len(nrow(scores)),function(i){
    m <- scores$cells[i]
    d <- scores$order[i]
    if(d<=3)sobolev_fine_score(x,(0:m)/m,families[d]) else order_fit(x,m,d)$score
  },0)
  i <- which.min(scores$score)
  m <- scores$cells[i]
  d <- scores$order[i]
  fit <- if(d<=3)spline_fit(x,families[d],knots=(0:m)/m) else order_project(order_fit(x,m,d))
  fit$selection <- list(cells=m,order=d,score=scores$score[i],candidates=scores)
  fit
}

sobolev_density <- function(fit,x){
  if(!is.null(fit$warp))return(spline_density(fit,x))
  y <- numeric(length(x))
  i <- which(x>=0 & x<=1)
  if(length(i))y[i] <- pmax(0,order_raw(fit,x[i])-fit$lambda)
  y[is.na(x)] <- NA_real_
  y
}
