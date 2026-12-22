# Exhaust small multinomial experiments on a fixed interval in the middle
# of [0,1]. Check the split risks, unbiased gain and derivative normalization.
# Polynomial coefficients are in increasing powers of u=x-1/2.
primitive <- function(a,u) sum(a*u^seq_along(a)/seq_along(a))
derivative <- function(a) a[-1]*seq_along(a[-1])
for(j in 0:3){
  w <- 1
  C <- 1
  if(j>0)for(k in seq_len(j)){
    w <- c(-w,w)
    C <- C*2^(k+1)
  }
  H <- .6
  a <- c(1, .35, -.5, .4, -.6)[seq_len(j+2)]
  a <- a/(primitive(a,.5)-primitive(a,-.5))
  g <- a
  if(j>0)for(k in seq_len(j))g <- derivative(g)
  m <- length(w)
  p <- diff(vapply(seq(-H/2,H/2,length.out=2*m+1),function(x)primitive(a,x),0))
  t <- sum(p)
  d <- sum(c(-w,w)*p)
  full <- rep(w,each=2)
  stopifnot(abs(C*sum(full*p)/H^(j+1)-g[1])<1e-8,
            abs(C*2^(j+2)*d/H^(j+2)-g[2])<1e-7)
  for(n in c(3,6,9)){
    # For four cells or fewer also enumerate directly the complete count law.
    if(j<2){
      y <- as.matrix(expand.grid(rep(list(0:n),2*m)))
      y <- y[rowSums(y)<=n,,drop=FALSE]
      T <- rowSums(y)
      prob <- apply(cbind(y,n-T),1,dmultinom,prob=c(p,1-t))
      one <- drop(y%*%full)*C/(n*H^(j+1))
      left <- drop(y[,1:m,drop=FALSE]%*%w)*C*2^(j+1)/(n*H^(j+1))
      right <- drop(y[,m+1:m,drop=FALSE]%*%w)*C*2^(j+1)/(n*H^(j+1))
      R1 <- (one-g[1])^2+g[2]^2*H^2/12
      R2 <- ((left-g[1]+g[2]*H/4)^2+(right-g[1]-g[2]*H/4)^2)/2+g[2]^2*H^2/48
      real <- sum(prob*(R2-R1))
      D <- drop(y%*%c(-w,w))
    }else{
      y <- as.matrix(expand.grid(0:n,0:n))
      y <- y[rowSums(y)<=n,,drop=FALSE]
      T <- rowSums(y)
      D <- y[,1]-y[,2]
      prob <- apply(cbind(y,n-T),1,dmultinom,prob=c((t+d)/2,(t-d)/2,1-t))
    }
    F <- C^2/H^(2*j+2)
    delta <- F*((2^(2*j+1)-1)*t/n-4^j*(1+1/n)*d^2)
    cutoff <- 1+(2-4^(-j))*(n-1)/(n+1)
    estimate <- F*4^j*(n+1)/(n^2*(n-1))*(cutoff*T-D^2)
    stopifnot(abs(sum(prob)-1)<1e-12,abs(sum(prob*estimate)/delta-1)<1e-10)
    if(j<2)stopifnot(abs(real/delta-1)<1e-10)
  }
}
cat("Dyadic normalization, split risk and unbiased score checks passed.\n")
