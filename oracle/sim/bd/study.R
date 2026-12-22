source("sim/whole/compare.R")
source("sim/bd/laws.R")
# For loss evaluation only. An isolated Pareto observation can lie so far
# out that a double cannot store its cell edges. Keep its exact count and
# width, bounding the true mass separately by width times a density bound.
eval_grid <- function(x,id){
 n <- length(x); h <- n^(-1/3); far <- abs(x)/h >= 2^52
 if(!any(far))return(line_grid(x))
 stopifnot(id==10,sum(far)==1,min(abs(x[!far]-x[far]))>2*h)
 M <- ceiling(2*n^(1/12));k <- ceiling(4*n^(5/12))
 g <- line_grid(x[!far],M=M,k=k)
 g$n <- n;g$tail_width <- h
 v <- x[!far & (x < -M | x >= M)]
 j <- floor((v-sign(v)*M)/h)
 key <- unique(j);p <- tabulate(match(j,key),length(key))
 g$tail <- data.frame(left=c(sign(key+.5)*M+key*h,x[far]),
   right=c(sign(key+.5)*M+(key+1)*h,x[far]),count=c(p,1),height=c(p,1)/(n*h))
 stopifnot(2*.25*(1+abs(x[far])-h)^(-1.5)/n<1e-25,
   tail(g$N,1)+sum(g$tail$count)==n)
 g
}
bd_projection <- function(x,id,law){
 n <- length(x)
 g <- eval_grid(x,id)
 F <- law$cdf(g$t)
 ta <- g$tail
 offset <- law$norm2+sum(ta$height*(ta$count/n-2*(law$cdf(ta$right)-law$cdf(ta$left))))
 score <- function(q){
   ix <- line_path(g,q)
   p <- diff(g$N[ix])/n
   offset+sum(p/diff(g$t[ix])*(p-2*diff(F[ix])))
 }
 bw <- line_bw(x,g,"sj")
 sj <- score(line_mass(x,g,bw$b))
 oracle <- score(F)
 stopifnot(oracle>0,sj>=oracle-1e-10)
 c(SJ=sj,oracle=oracle,outside=sum(ta$count)/n,bw=bw$b)
}
bd_trial <- function(id,n,r,seed=12500000L+id*100000L+as.integer(log2(n))*1000L+r){
 set.seed(seed)
 law <- bd_law(id)
 x <- law$draw(n)
 fit <- bd_projection(x,id,law)
 reg <- function(w){
  j <- floor(x/w)
  ii <- unique(j)
  p <- tabulate(match(j,ii),length(ii))/n
  law$norm2+sum(p/w*(p-2*(law$cdf((ii+1)*w)-law$cdf(ii*w))))
 }
 fd <- reg(2*IQR(x)*n^(-1/3))
 warn <- FALSE
 wand <- tryCatch(withCallingHandlers(reg(KernSmooth::dpih(x)),warning=function(w){
   warn <<- TRUE; invokeRestart("muffleWarning")
 }),error=function(e)NA_real_)
 vals <- regular_pair(x,law)
 irr <- if(requireNamespace("histogram",quietly=TRUE)) getFromNamespace("histogram.irregular","histogram") else histogram.irregular
 rmg <- tryCatch({
    obj <- irr(x,grid="data",penalty="default",verbose=FALSE,plot=FALSE)
    v <- obj$H
    if(vals[3]>=obj$lhvalue)vals[1] else loss(law,head(v$breaks,-1),diff(v$breaks),v$density)
 },error=function(e){message(conditionMessage(e));NA_real_})
 data.frame(id,n,rep=r,seed,SJ=fit[["SJ"]],oracle=fit[["oracle"]],FD=fd,Wand=wand,BR=vals[1],RMG=rmg,
   outside=fit[["outside"]],bw=fit[["bw"]],wand_warn=warn)
}
if(sys.nframe()==0){
 lib <- normalizePath(commandArgs(TRUE)[1],mustWork=TRUE)
 cl <- parallel::makeCluster(8)
 parallel::clusterExport(cl,"lib")
 invisible(parallel::clusterEvalQ(cl,{source("sim/bd/study.R");dyn.load(lib);stopifnot(is.loaded("whole_dp"));NULL}))
 jobs <- expand.grid(id=bd_ids,n=c(256,4096,65536),batch=0:19)
 dir.create("../.lake/bd",recursive=TRUE,showWarnings=FALSE)
 z <- parallel::parLapplyLB(cl,split(jobs,seq_len(nrow(jobs))),function(j){
   part <- do.call(rbind,lapply(1:5,function(k)bd_trial(j$id,j$n,j$batch*5+k)))
   saveRDS(part,sprintf("../.lake/bd/%d_%d_%d.rds",j$id,j$n,j$batch))
   part
 },chunk.size=1)
 parallel::stopCluster(cl)
 write.csv(do.call(rbind,z),"sim/bd/runs.csv",row.names=FALSE)
}
