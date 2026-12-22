# Source sim/edge_exponents.R first. Fits on the open unit interval.
# Exponents are powers, not the usual beta shape parameters.
ep_validate <- function(x,limits){
  stopifnot(is.numeric(x),length(x)>=3,all(is.finite(x)),all(x>0 & x<1),
            length(limits)==2,all(is.finite(limits)),limits[1]>-.5,
            limits[1]<=0,limits[2]>0)
}

# Conditional on t=d/H <= 1. Ratio polynomial (1-r)(1-t) + r*t.
# Optimize the exponent and local endpoint height fraction together.
ep_local_side <- function(d,H,limits){
  t <- d[d<=H]/H
  if(length(t)<3)return(c(power=0,r=.5,width=H,fallback=1))
  u <- 1-t
  v <- 2*t-1
  lt <- mean(log(t))
  # Z=(1-r+r*A)/(A*(A+1)), A=a+1.
  objective <- function(z){
    A <- 1+z[1]
    r <- z[2]
    log1p(r*(A-1))-log(A)-log1p(A)-z[1]*lt-mean(log(pmax(1e-100,u+r*v)))
  }
  gradient <- function(z){
    A <- 1+z[1]
    r <- z[2]
    c(r/(1+r*(A-1))-1/A-1/(A+1)-lt,
      (A-1)/(1+r*(A-1))-mean(v/pmax(1e-100,u+r*v)))
  }
  start <- max(limits[1],min(limits[2],-1/lt-1))
  run <- function(a,r)optim(c(a,r),objective,gradient,method="L-BFGS-B",
    lower=c(limits[1],1e-9),upper=c(limits[2],1-1e-9),
    control=list(factr=1e5,pgtol=1e-8))
  fits <- list(run(start,.5),run(max(limits[1],start-.8),.9))
  best <- fits[[which.min(vapply(fits,function(f)f$value,0))]]
  if(best$convergence!=0){
    retry <- nlminb(best$par,objective,gradient,lower=c(limits[1],1e-9),upper=c(limits[2],1-1e-9))
    if(retry$convergence==0 && retry$objective<best$value+1e-8)best <- retry
  }
  c(power=best$par[1],r=best$par[2],width=H,fallback=as.numeric(best$convergence!=0))
}
ep_local <- function(x,limits=c(-.49,4),pilot=NULL){
  ep_validate(x,limits)
  if(is.null(pilot))pilot <- edge_exponents(x,2,limits)
  a <- ep_local_side(x,min(.5,pilot$left$width),limits)
  b <- ep_local_side(1-x,min(.5,pilot$right$width),limits)
  list(power=unname(c(a[1],b[1])),left=a,right=b)
}

# Piecewise Gauss-Legendre integration. Use an eighth-power substitution
# in the two edge spans. Store both distances to avoid subtracting from 1.
ep_rule <- function(m,k=40L){
  stopifnot(m>=2,m==as.integer(m),k>=4)
  i <- seq_len(k-1)
  M <- matrix(0,k,k)
  M[cbind(i,i+1)] <- i/sqrt(4*i^2-1)
  E <- eigen(M+t(M),symmetric=TRUE)
  z <- (E$values+1)/2
  w <- E$vectors[1,]^2
  j <- rep(seq_len(m),each=k)
  v <- rep(z,m)
  dv <- rep(w,m)
  left <- j==1
  right <- j==m
  v[left] <- z^8
  v[right] <- 1-z^8
  dv[left] <- dv[right] <- w*8*z^7
  x <- (j-1+v)/m
  y <- (m-j+1-v)/m
  y[right] <- z^8/m
  B <- matrix(0,length(j),m+1)
  B[cbind(seq_along(j),j)] <- 1-v
  B[cbind(seq_along(j),j+1)] <- v
  X <- cbind(log(x),log(y),B[,-1,drop=FALSE])
  list(m=m,x=x,y=y,j=j,B=B,X=X,w=dv/m,logw=log(dv/m))
}

ep_stats <- function(x,m){
  j <- pmin(m,1L+floor(m*x))
  v <- m*x-(j-1)
  right <- numeric(m)
  a <- rowsum(matrix(v,ncol=1),j,reorder=FALSE)
  right[as.integer(rownames(a))] <- a[,1]
  hat <- (c(tabulate(j,m)-right,0)+c(0,right))/length(x)
  list(hat=hat,stat=c(mean(log(x)),mean(log1p(-x)),hat[-1]))
}

# Joint log likelihood of x^a(1-x)^b exp(linear spline). Fix the
# first log height to zero. A uniform pseudo-observation stabilizes
# sparse spans. Its log moments are -1 at both ends.
ep_global <- function(x,m=max(2,round(length(x)^.2)),limits=c(-.49,4),
                      rule=ep_rule(m),stats=ep_stats(x,m),pseudo=1,fixed=NULL){
  ep_validate(x,limits)
  ep_global_moments(stats$stat,length(x),rule,limits,pseudo,fixed)
}
ep_global_moments <- function(stat,n,rule,limits=c(-.49,4),pseudo=1,fixed=NULL){
  m <- rule$m
  stopifnot(pseudo>=0,length(stat)==m+2)
  target <- (n*stat+pseudo*c(-1,-1,rep(1/m,m-1),.5/m))/(n+pseudo)
  X <- rule$X
  objective <- function(theta,deriv=FALSE){
    lp <- rule$logw+drop(X%*%theta)
    L <- max(lp)
    p <- exp(lp-L)
    Z <- L+log(sum(p))
    value <- Z-sum(theta*target)
    if(!deriv)return(value)
    p <- p/sum(p)
    mu <- drop(crossprod(p,X))
    list(value=value,grad=mu-target,H=crossprod(X,p*X)-tcrossprod(mu),logZ=Z)
  }
  lower <- c(rep(limits[1],2),rep(-Inf,m))
  upper <- c(rep(limits[2],2),rep(Inf,m))
  th <- numeric(m+2)
  if(!is.null(fixed)){
    stopifnot(length(fixed)==2,all(fixed>=limits[1] & fixed<=limits[2]))
    th[1:2] <- lower[1:2] <- upper[1:2] <- fixed
  }
  for(it in 1:60){
    z <- objective(th,TRUE)
    g <- z$grad
    if(max(abs(th-pmin(upper,pmax(lower,th-g))))<1e-9)break
    # Solve the box-constrained Newton problem on the two power
    # coordinates via the Schur complement, then recover the heights.
    J <- z$H+diag(1e-12,m+2)
    U <- solve(J[-(1:2),-(1:2),drop=FALSE],cbind(g[-(1:2)],J[-(1:2),1:2]))
    S <- J[1:2,1:2]-J[1:2,-(1:2)]%*%U[,2:3]
    d <- g[1:2]-drop(J[1:2,-(1:2)]%*%U[,1])
    step <- if(is.null(fixed))drop(solve(S,-d)) else c(0,0)
    lo <- lower[1:2]-th[1:2]
    hi <- upper[1:2]-th[1:2]
    if(any(step<lo | step>hi)){
      a <- c(lo[1],hi[1])
      b <- c(lo[2],hi[2])
      choices <- rbind(cbind(a,pmin(hi[2],pmax(lo[2],-(d[2]+S[2,1]*a)/S[2,2]))),
                       cbind(pmin(hi[1],pmax(lo[1],-(d[1]+S[1,2]*b)/S[1,1])),b))
      step <- choices[which.min(drop(choices%*%d)+rowSums((choices%*%S)*choices)/2),]
    }
    delta <- c(step,-drop(U%*%c(1,step)))
    t <- 1
    while(t>1e-10 && objective(th+t*delta)>z$value+.01*t*sum(g*delta))t <- t/2
    th <- pmin(upper,pmax(lower,th+t*delta))
  }
  z <- objective(th,TRUE)
  list(power=th[1:2],co=c(0,th[-(1:2)])-z$logZ,m=m,logfit=TRUE,
       iterations=it,kkt=max(abs(th-pmin(upper,pmax(lower,th-z$grad)))))
}

# Weighted least squares on the same grid given any pair of exponents.
# Project negative nodal heights to zero and renormalize by their mass.
ep_weighted <- function(x,power,m=max(2,round(length(x)^.2)),rule=ep_rule(m),
                        stats=ep_stats(x,m)){
  stopifnot(length(power)==2,all(power>-.5),rule$m==m)
  w <- rule$w*exp(drop(rule$X[,1:2]%*%power))
  B <- rule$B
  co <- pmax(0,solve(crossprod(B,w*B),stats$hat))
  co <- co/sum(w*drop(B%*%co))
  list(power=power,co=co,m=m,logfit=FALSE)
}
ep_density <- function(fit,x){
  y <- numeric(length(x))
  i <- which(x>0 & x<1)
  v <- approx((0:fit$m)/fit$m,fit$co,x[i])$y
  y[i] <- x[i]^fit$power[1]*(1-x[i])^fit$power[2]*if(fit$logfit)exp(v) else v
  y[is.na(x)] <- NA_real_
  y
}
