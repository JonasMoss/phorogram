# Base R only. Target laws give cumulative mass and cumulative first moment
# so that the ISE is integrated over the fitted pieces, not a scoring grid.
beta_law <- function(a,b,p=rep(1/length(a),length(a))) {
  stopifnot(length(a)==length(b),abs(sum(p)-1)<1e-12)
  mix <- function(x,fun) Reduce('+',lapply(seq_along(a),function(i) p[i]*fun(x,a[i],b[i])))
  list(draw=function(n) {
    i <- sample.int(length(p),n,replace=TRUE,prob=p)
    rbeta(n,a[i],b[i])
  }, pdf=function(x) mix(x,dbeta), cdf=function(x) mix(x,pbeta),
  moment=function(x) mix(x,function(x,a,b) a/(a+b)*pbeta(x,a+1,b)),
  norm2=sum(outer(seq_along(p),seq_along(p),function(i,j)
    p[i]*p[j]*exp(lbeta(a[i]+a[j]-1,b[i]+b[j]-1)-lbeta(a[i],b[i])-lbeta(a[j],b[j])))))
}
step_law <- function(t,p) {
  h <- diff(t); y <- p/h
  stopifnot(all(h>0),abs(sum(p)-1)<1e-12)
  idx <- function(x) findInterval(x,t,all.inside=TRUE)
  list(draw=function(n) {
    j <- sample.int(length(p),n,replace=TRUE,prob=p)
    t[j]+h[j]*runif(n)
  },pdf=function(x) y[idx(x)],
  cdf=function(x) {j<-idx(x); c(0,cumsum(p))[j]+y[j]*(x-t[j])},
  moment=function(x) {j<-idx(x); c(0,cumsum(y*diff(t^2)/2))[j]+y[j]*(x^2-t[j]^2)/2},
  norm2=sum(p*y))
}
grid <- function(m) (0:m)/m
# Rozenholc, Mildenberger & Gather, simulation study f13-f16.
p5 <- c(.15,.35,.20,.10,.20)
p10 <- c(.01,.18,.16,.07,.06,.01,.06,.37,.06,.02)
laws <- list(Uniform=beta_law(1,1), Linear=beta_law(2,1), Quadratic=beta_law(3,1),
  Skew=beta_law(2,6), Twins=beta_law(c(6,20),c(20,6)),
  Spike=beta_law(c(1,120),c(1,45),c(.75,.25)))
stress_laws <- list(RMG13=step_law(grid(5),p5),RMG14=step_law(c(0,.13,.34,.61,.65,1),p5),
  RMG15=step_law(grid(10),p10),
  RMG16=step_law(c(0,.02,.07,.14,.44,.53,.56,.67,.77,.91,1),p10))

hist_fit <- function(x,t) {
  h <- diff(t)
  stopifnot(all(h>0))
  list(t=t,y=tabulate(findInterval(x,t,left.open=TRUE,all.inside=TRUE),length(h))/(length(x)*h))
}
hist_ise <- function(fit,law) {
  y <- fit$y; t <- fit$t
  law$norm2 + sum(y*(y*diff(t)-2*diff(law$cdf(t))))
}
pilot <- function(x,practical=FALSE,k_override=NULL,pooled=FALSE) {
  n <- length(x)
  L <- if(practical) floor(n^.75) else floor(sqrt(n))
  k <- if(practical) max(2,round(2*L^.2)) else floor(L^.2 + 1e-12)
  if(!is.null(k_override)) k <- k_override
  if(k<2) return(list(t=c(0,1),y=1,k=k,L=L))
  delta <- L^(-.1)*if(practical) .1 else 1
  F <- hist_fit(x[seq_len(L)],grid(k))$y
  D <- k*diff(F)
  left <- c(D[1],D); D <- c(D,tail(D,1))
  if(pooled) D <- sqrt((D^2+left^2)/2)
  q <- pmax(delta,(D^2/(6*(F+delta)))^(1/3))
  ell <- ceiling((n-L)^(1/3)*q/k)
  t <- c(0,unlist(lapply(seq_len(k),function(j) (j-1+seq_len(ell[j])/ell[j])/k)))
  c(hist_fit(x[-seq_len(L)],t),list(k=k,L=L,children=ell))
}

# Linear finite element projection. Each row of the hat design has two
# nonzero entries. Prefix sums avoid refitting n leave-one-out models.
candidates <- c(1:12,14,16,18,20,24,28,32,40,48,56,64,80,96,128)
gram <- function(m) {
  G <- diag(c(2,rep(4,m-1),2))
  G[abs(row(G)-col(G))==1] <- 1
  G/(6*m)
}
matrices <- lapply(candidates,function(m) solve(gram(m)))
select_models <- function(x) {
  n <- length(x); z <- sort(x)
  s1 <- c(0,cumsum(z)); s2 <- c(0,cumsum(z^2))
  scores <- vapply(seq_along(candidates),function(i) {
    m <- candidates[i]; t <- grid(m)
    ix <- 1L+findInterval(t,z)
    counts <- diff(ix); j <- 0:(m-1)
    sx <- diff(s1[ix]); u <- m*sx-j*counts
    u2 <- m*m*diff(s2[ix])-2*m*j*sx+j*j*counts
    b <- (c(counts-u,0)+c(0,u))/n
    H <- matrices[[i]]; d <- diag(H)
    leverage <- sum(d[1:m]*(counts-2*u+u2)+2*H[cbind(j+1,j+2)]*(u-u2)+d[j+2]*u2)
    # LOO least squares for the unconstrained projection, then project once.
    cv <- function(norm2,tr) (2*tr/n-(n+1)*norm2)/(n-1)
    nz <- counts[counts>0]
    c(cv(m*sum(counts^2)/n^2,n*m),cv(sum(b*(H%*%b)),leverage),
      m-1+log(m)^2.5-sum(nz*log(m*nz/n)))
  },numeric(3))
  # Include the constant model in spline selection.
  i <- which.min(c(-1,scores[2,]))-1L
  spline <- if(i==0) list(t=c(0,1),y=c(1,1)) else {
    m <- candidates[i]; t <- grid(m)
    ix <- 1+findInterval(t,z); u <- m*diff(s1[ix])-(0:(m-1))*diff(ix)
    b <- (c(diff(ix)-u,0)+c(0,u))/n
    project(t,drop(matrices[[i]]%*%b))
  }
  list(cv=hist_fit(x,grid(candidates[which.min(scores[1,])])),
       br=hist_fit(x,grid(candidates[which.min(scores[3,])])),
       spline=spline, spline_m=if(i==0) 0 else candidates[i],scores=scores)
}
trap <- function(t,y) sum(diff(t)*(y[-1]+y[-length(y)])/2)
# Exact mass of (linear interpolant - lambda)_+, including crossing cells.
project <- function(t,y) {
  if(min(y)>=0) return(list(t=t,y=y))
  a <- y[-length(y)]; b <- y[-1]; w <- diff(t)
  hi <- pmax(a,b); lo <- pmin(a,b)
  mass <- function(lambda) {
    cross <- lo<lambda & hi>lambda
    sum(w*pmax(lo-lambda,0)+w*(hi-lo)/2*(lo>=lambda))+
      sum(w[cross]*(hi[cross]-lambda)^2/(2*(hi[cross]-lo[cross])))
  }
  lambda <- uniroot(function(z) mass(z)-1,c(0,max(y)),tol=1e-12)$root
  j <- which(lo<lambda & hi>lambda)
  knots <- sort(c(t,t[j]+w[j]*(lambda-a[j])/(b[j]-a[j])))
  list(t=knots,y=pmax(approx(t,y,xout=knots)$y-lambda,0))
}
linear_ise <- function(fit,law,P=diff(law$cdf(fit$t)),M=diff(law$moment(fit$t))) {
  t <- fit$t; w <- diff(t); a <- fit$y[-length(t)]; b <- fit$y[-1]
  cross <- sum(a*P+(b-a)/w*(M-t[-length(t)]*P))
  law$norm2 + sum(w*(a*a+a*b+b*b)/3)-2*cross
}
# Gaussian KDE with reflection at 0 and 1 and a bandwidth from the original data.
# Reflected Gaussian smoothing on [0,1] in the cosine basis.
# Approximate LOO by rounding observations to 4096 cell midpoints.
bandwidths <- exp(seq(log(.002),log(.5),length.out=41))
modes <- 1:1400
weights <- exp(-.5*outer(bandwidths,pi*modes)^2)
cosine_kde <- function(x,res=2048) {
  m <- 4096L; n <- length(x)
  bins <- tabulate(pmin(m,1L+floor(m*x)),m)
  j <- 1:(2*length(modes))
  cf <- Re(fft(c(bins,rev(bins)))[j+1L]*exp(-1i*pi*j/(2*m)))/(2*n)
  c2 <- cf[modes]^2
  # cos^2(x) = (1+cos(2x))/2 gives the diagonal self-contribution.
  loo <- (n*c2-.5*(1+cf[2*modes]))/(n-1)
  score <- drop((weights^2)%*%c2 - 2*weights%*%loo)
  i <- which.min(score)
  z <- complex(length.out=2*(res-1)); z[1] <- 1
  z[1+modes] <- z[length(z)+1-modes] <- weights[i,]*cf[modes]
  y <- pmax(Re(fft(z,inverse=TRUE))[seq_len(res)],0)
  t <- grid(res-1)
  list(t=t,y=y/trap(t,y),bw=bandwidths[i],scores=score)
}


