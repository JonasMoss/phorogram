source("sim/whole/hist.R")
source("sim/whole/densities.R")
laws <- lapply(mw_densities,function(a){
 w <- a$w; mu <- a$mu; s <- a$sd
 list(label=a$label,draw=function(n){
   i <- sample.int(length(w),n,replace=TRUE,prob=w)
   rnorm(n,mu[i],s[i])
 },F=function(x) Reduce("+",lapply(seq_along(w),function(i) w[i]*pnorm(x,mu[i],s[i]))),
 norm=sum(outer(w,w)*dnorm(outer(mu,mu,"-"),sd=sqrt(outer(s*s,s*s,"+")))))
})
laws$cauchy <- list(label="Cauchy",draw=rcauchy,F=pcauchy,norm=1/(2*pi))
loss <- function(g,F,ix){
 p <- diff(g$N[ix])/g$n
 sum(p/diff(g$t[ix])*(p-2*diff(F[ix])))
}
constant <- function(g,law){
 z <- g$tail
 law$norm+sum(z$height*(z$count/g$n-2*(law$F(z$right)-law$F(z$left))))
}
oracle <- function(g,law,block=Inf){
 F <- law$F(g$t)
 constant(g,law)+loss(g,F,line_path(g,F,block))
}
trial <- function(id,n,r,checks=FALSE){
 law <- laws[[id]]
 seed <- 6900000L+100000L*id+1000L*as.integer(log2(n))+r
 set.seed(seed)
 x <- law$draw(n)
 g <- line_grid(x)
 F <- law$F(g$t)
 C <- constant(g,law)
 ix <- line_path(g,F)
 best <- C+loss(g,F,ix)
 one <- function(method){
   bw <- line_bw(x,g,method)
   q <- line_mass(x,g,bw$b)
   j <- line_path(g,q)
   c(C+loss(g,F,j),bw$b,length(j)-1,as.numeric(bw$fallback))
 }
 fit <- vapply(c("log","sj1000","fixed"),one,numeric(4))
 stopifnot(best>0,min(fit[1,])>=best-1e-10)
 out <- data.frame(id=names(laws)[id],n,rep=r,seed,oracle=best,
      logref=fit[1,1],sj=fit[1,2],fixed=fit[1,3],
      bw_log=fit[2,1],bw_sj=fit[2,2],fallback=fit[4,2],
      bins_oracle=length(ix)-1,bins_log=fit[3,1],bins_sj=fit[3,2],
      outside=sum(g$tail$count)/n,row.names=NULL)
 if(checks){
    out$finer <- oracle(line_grid(x,k=2*g$k),law)
    out$wider <- oracle(line_grid(x,M=2*g$M),law)
    out$blocked <- oracle(g,law,g$k)
    stopifnot(out$finer<=best+1e-10,out$blocked>=best-1e-10)
 }
 out
}

if(sys.nframe()==0){
 args <- commandArgs(TRUE)
 lib <- normalizePath(args[1],mustWork=TRUE)
 workers <- as.integer(args[2])
 B <- as.integer(args[3])
 jobs <- expand.grid(id=seq_along(laws),n=c(256,4096,65536),batch=0:(B/10-1))
 cl <- parallel::makeCluster(workers)
 parallel::clusterExport(cl,"lib")
 parallel::clusterEvalQ(cl,{source("sim/whole/study.R");dyn.load(lib);stopifnot(is.loaded("whole_dp"));NULL}) -> ready
 out <- parallel::parLapplyLB(cl,split(jobs,seq_len(nrow(jobs))),function(job){
   do.call(rbind,lapply(1:10,function(j)trial(job$id,job$n,job$batch*10+j,job$batch<3)))
 },chunk.size=1)
 parallel::stopCluster(cl)
 sensitivity <- do.call(rbind,out[vapply(out,ncol,0L)>ncol(out[[length(out)]])])
 basic <- do.call(rbind,lapply(out,function(a)a[names(out[[length(out)]])]))
 write.csv(basic,"sim/whole/runs.csv",row.names=FALSE)
 write.csv(sensitivity,"sim/whole/sensitivity.csv",row.names=FALSE)
 print(aggregate(cbind(oracle,logref,sj,fixed)~id+n,basic,mean),digits=3)
}

