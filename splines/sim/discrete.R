source("sim/critical_common.R")
# Exact population projection error and conditional count moments.
risk <- function(C,U,n,t,p){
 K <- length(C); r <- n^(1/3)
 q <- (1-t)*U+t*max(1,mean(U))
 m <- max(1,round(r*mean(q)))
 if(m==1) knots <- c(0,1) else {
  F <- c(0,cumsum(q))/sum(q)
  y <- (1:(m-1))/m
  j <- findInterval(y,F,left.open=TRUE)
  knots <- c(0,(j-1+(y-F[j])/(F[j+1]-F[j]))/K,1)
 }
 w <- diff(knots); mid <- head(knots,-1)+w/2-.5
 stopifnot(min(w)>0)
 bias <- sum(12*mid^2*w^3+w^5/5)
 av <- .5+6*mid^2+w^2/2
 refill <- sum(av*(1-w*av))
 u <- sort(unique(c(knots,(0:K)/K)))
 l <- diff(u); v <- head(u,-1)+l/2
 j <- pmin(K,floor(v*K)+1)
 mass <- l*(.5+6*(v-.5)^2+l^2/2)
 ratio <- C[j]/(n*p[j])
 at <- match(knots,u)
 bybin <- function(x) diff(c(0,cumsum(x))[at])
 reuse <- sum((bybin(mass*ratio*(1-mass/p[j]))+n*bybin(mass*(ratio-1))^2)/w)
 stopifnot(max(abs(bybin(mass)-w*av))<1e-11)
 c(reuse=r^2*bias+reuse/r,refill=r^2*bias+refill/r)
}
set.seed(288317)
z <- list()
for(K in c(32,64,128,256)){
 n <- K^5/1024
 p <- (.5+6*((1:K-.5)/K-.5)^2+.5/K^2)/K
 C <- counts(n,p,3000)
 i <- seq(1,K,2)
 U <- (pilot(C,n)+pilot(C[i,]+C[i+1,],n)[rep(1:(K/2),each=2),])/2
 eta <- c(0,.0025,.005,.01,.02,.04,.08,.16,.32,1.85*K^(-.75))
 R <- sapply(eta,function(t) vapply(1:ncol(C),function(j) risk(C[,j],U[,j],n,t,p),numeric(2)),simplify="array")
 d <- sweep(R[1,,],1,R[1,,1])
 z[[length(z)+1]] <- data.frame(K,n,eta,reuse=colMeans(R[1,,]),refill=colMeans(R[2,,]),delta=colMeans(d),se=apply(d,2,sd)/sqrt(ncol(C)))
 print(z[[length(z)]][unique(c(1,which.min(colMeans(d)),length(eta))),],digits=5)
}
write.csv(do.call(rbind,z),"sim/discrete.csv",row.names=FALSE)
