# Continuous criterion only. f(x)=1/2+6(x-1/2)^2. Use symmetry and x-1/2=u^3/2.
source("sim/critical_common.R")
set.seed(157899)
rows <- lapply(c(64,128,256,512,1024,2048),function(K){
 n <- K^5/1024
 m2 <- (((1:K)-.5)/K-.5)^2+1/(12*K^2)
 F <- .5+6*m2
 C <- counts(n,F/K,1500)
 i <- seq(1,K,2)
 U <- (pilot(C,n)+pilot(C[i,]+C[i+1,],n)[rep(1:(K/2),each=2),])/2
 d <- matrix(pmax(1,colMeans(U)),K,ncol(U),byrow=TRUE)-U
 score <- function(t) colMeans((F-24*m2/(U+t*d)^3)*d)
 root <- uniroot(function(t)mean(score(t)),c(1/K^3,1),tol=1e-10)$root
 se <- sd(score(root))/sqrt(ncol(U))/mean(72*m2*d^2/(U+root*d)^4)
 D <- colMeans(12*m2*(U==0))*K^3/B^2
 data.frame(K,n,eta=root,scaled=root*K^.75,se_scaled=se*K^.75,D=mean(D),prediction=(2*mean(D)/H)^.25)
})
z <- do.call(rbind,rows)
print(c(B=B,H=H));print(z)
write.csv(z,"sim/critical.csv",row.names=FALSE)
