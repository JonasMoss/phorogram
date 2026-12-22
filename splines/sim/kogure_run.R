source("sim/jh_laws.R")
source("sim/kogure.R")
# Check the full score by refitting after dropping each observation.
x <- c(0,.03,.15,.25,.5,.51,.55,.87,1)
n <- length(x)
for(B in 1:4){
 s <- kogure_scores(x,B,5)
 for(j in 1:5){
  h <- kogure_fit(x,s,j)
  loo <- vapply(seq_along(x),function(i){
    a <- hist_fit(x[-i],h$t)
    a$y[findInterval(x[i],a$t,left.open=TRUE,all.inside=TRUE)]
  },0)
  stopifnot(abs(sum(h$y^2*diff(h$t))-2*mean(loo)-B*sum(apply(s[,1:j,drop=FALSE],1,min))/(n^2*(n-1)))<1e-10)
 }
}
d <- read.csv("sim/jh/default_runs.csv")
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in unique(d$n)){
  set.seed(309827+100000*k+n)
  caps <- ceiling(c(1,3,6)*n^(8/45))
  a <- t(replicate(200,{
   x <- law$draw(n)
   fits <- list()
   for(w in 1:2){
    s <- kogure_scores(x,round(n^.2/w),max(caps))
    fits <- c(fits,lapply(caps,function(u) kogure_fit(x,s,u)))
   }
   names(fits) <- paste0("K",rep(1:2,each=3),c(1,3,6))
   c(vapply(fits,hist_ise,0,law=law),setNames(vapply(fits,function(h)length(h$y),0),paste0("bins",names(fits))),check=hist_ise(hist_fit(x,grid(5)),law))
  }))
  z <- d[d$id==k & d$n==n,]
  test <- z$dense_bins==5
  stopifnot(all(abs(a[test,"check"]-z$Dense[test])<1e-9),all(is.finite(a)))
  rows[[length(rows)+1]] <- cbind(z,a)
 }
 cat(k,"done\n")
}
write.csv(do.call(rbind,rows),"sim/jh/kogure_runs.csv",row.names=FALSE)
