source("sim/critical_common.R")
# Stationary point at 1/2. Measure knot phase and actual lengths in units of h.
set.seed(601903)
sim <- function(K,R=500,n=K^5/1024){
 i <- seq(1,K,2)
 p <- (.5+6*((1:K-.5)/K-.5)^2+.5/K^2)/K
 C <- counts(n,p,R)
 U <- (pilot(C,n)+pilot(C[i,]+C[i+1,],n)[rep(1:(K/2),each=2),])/2
 center <- K/2
 Ahat <- colMeans(U)
 m <- round(n^(1/3)*Ahat)
 phase <- m*colSums(U[1:center,])/colSums(U)
 u <- phase%%1
 # probability of ties at exact integers kept separately
 gaps <- function(v,target){
  z <- apply(v,2,cumsum)
  y <- colSums(z<rep(target,each=nrow(v)))
  # Invert the cumulative masses within the adjoining cells.
  before <- rbind(0,z)[cbind(y+1,1:R)]
  y+(target-before)/v[cbind(y+1,1:R)]
 }
 unit <- colSums(U)/m
 left <- gaps(U[center:1,],u*unit)
 right <- gaps(U[(center+1):K,],(1-u)*unit)
 data.frame(K,n,m,phase=u,left,right,width=left+right,
  masserr=n^(1/3)*(Ahat-B),offset=phase-m/2,zero=U[center,]==0 & U[center+1,]==0)
}
x <- do.call(rbind,lapply(c(64,128,256,512),function(K) do.call(rbind,lapply(1:16,function(j) sim(K)))))
stopifnot(all(is.finite(x$width)),min(x$width)>0)
s <- do.call(rbind,lapply(split(x,x$K),function(z){
 data.frame(K=z$K[1],n=z$n[1],m=mean(z$m),sd_m=sd(z$m),sd_offset=sd(z$offset),
  cos1=mean(cos(2*pi*z$phase)),cos2=mean(cos(4*pi*z$phase)),aligned=mean(cos(2*pi*z$offset)),
  mean_width=mean(z$width),t(quantile(z$width,c(.1,.5,.9))),zero=mean(z$zero))
}))
print(s,digits=4)
write.csv(s,"sim/phase.csv",row.names=FALSE)
source("sim/phase_plot.R")
