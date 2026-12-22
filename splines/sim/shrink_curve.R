# Paired diagnostic. Sweep the single pre-boundary mixture, no additional shrinkage.
source("sim/jh_laws.R")
source("sim/boundary.R")
etas <- c(.01,.05,.1,.2,.35,.5,.65,.8,1)
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in c(100,1000,10000)){
  set.seed(130801+100000*k+n)
  K <- 2*max(2,round(2*n^.2)); r <- n^(1/3)
  weights <- c(etas,K/(K+r))
  a <- replicate(200,{
   x <- law$draw(n)
   vapply(weights,function(e){
    b <- balanced_hist(x,TRUE,FALSE,TRUE,e)
    hist_ise(boundary_hist(x,b,full=TRUE),law)
   },0)
  })
  stopifnot(all(is.finite(a)),min(a)>=-1e-8)
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,eta=weights,rule=c(rep("grid",length(etas)),"resolution"),
     mise=rowMeans(a),se=apply(a,1,sd)/sqrt(ncol(a)),
     paired_se=apply(sweep(a,2,a[nrow(a),]),1,sd)/sqrt(ncol(a)))
 }
 cat(k,"done\n")
}
z <- do.call(rbind,rows)
write.csv(z,"sim/jh/shrink_curve.csv",row.names=FALSE)
for(i in unique(z$n)){
 s <- subset(z,n==i & rule=="grid")
 m <- xtabs(mise~id+eta,s)
 print(i);print(colnames(m)[apply(m,1,which.min)])
 print(round(colMeans(m)/mean(subset(z,n==i & rule=="resolution")$mise),3))
}
