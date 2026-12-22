source("sim/jh_laws.R")
source("sim/local_variants.R")
run_target <- function(k){
 law <- law_jh(k)
 rows <- list()
 for(n in unique(d$n)){
  z <- d[d$id==k & d$n==n,]
  set.seed(309827+100000*k+n)
  bs <- pmax(2,round(multipliers*n^.2))
  a <- t(replicate(200,{
    x <- law$draw(n)
    sx <- sort(x)
    fit <- lapply(unique(bs),function(b){
     ts <- local_grids(x,b)
     vapply(ts,function(t){
       h <- diff(t)
       p <- diff(law$cdf(t))
       y <- diff(findInterval(t,sx))/(h*n)
       stopifnot(all(h>0),abs(sum(h*y)-1)<1e-8)
       law$norm2+sum(y*(h*y-2*p))
     },0)
    })
    unlist(fit[match(bs,unique(bs))],use.names=FALSE)
  }))
  colnames(a) <- as.vector(outer(families,multipliers,paste,sep="_"))
  stopifnot(all(is.finite(a)),all(a>0),max(abs(a[,1]-z$Local))<1e-8)
  rows[[length(rows)+1]] <- cbind(z[,c("id","n","rep","C1","Reg","BR","K11")],a)
 }
 do.call(rbind,rows)
}
d <- read.csv("sim/jh/local_runs.csv")
cl <- parallel::makeCluster(4)
parallel::clusterEvalQ(cl,{source("sim/jh_laws.R");source("sim/local_variants.R");NULL})
parallel::clusterExport(cl,c("d","run_target"))
results <- tryCatch(parallel::parLapplyLB(cl,ids,run_target),finally=parallel::stopCluster(cl))
write.csv(do.call(rbind,results),"sim/jh/variant_runs.csv",row.names=FALSE)
