# Run from the project root. Reuse earlier paired samples exactly.
source("sim/whole/study.R")
whole_laws <- laws
source("../splines/sim/audit_lib.R")
source("../splines/sim/quarter_hist.R")
if(requireNamespace("histogram",quietly=TRUE)){
 stopifnot(packageVersion("histogram")==package_version("0.0-25"))
 histogram <- histogram::histogram
}else{
 fs <- list.files("../.lake/histogram/R","[.]R$",full.names=TRUE)
 stopifnot(length(fs)==8)
 for(f in fs)source(f)
}
# Regular BR penalty and leave-one-out ISE CV on the sample range.
regular_pair <- function(x,law){
 x <- sort(x); n <- length(x); span <- diff(range(x))
 y <- (x-x[1])/span
 m <- seq_len(min(1000,floor(n/log(n))))
 a <- vapply(m,function(j){
   k <- diff(c(0L,findInterval(seq_len(j-1)/j,y),n))
   b <- k[k>0]
   c(sum(b*log(j*b/n))-j-log(j)^2.5,j*((n+1)*sum(as.double(b)^2)/n^2-2))
 },c(0,0))
 scores <- vapply(apply(a,1,which.max),function(j){
   w <- span/j
   k <- diff(c(0L,findInterval(seq_len(j-1)/j,y),n))
   loss(law,x[1]+(seq_len(j)-1)*w,rep(w,j),k/(n*w))
 },0)
 c(scores,max(a[1,])-n*log(span)+1)
}
bench <- function(a){
 set.seed(a$seed)
 model <- whole_laws[[a$id]]
 n <- a$n
 x <- model$draw(n)
 law <- list(cdf=model$F,norm2=model$norm)
 reg <- function(w){
  b <- sparse_cells(x,w)
  loss(law,b$index*w,rep(w,length(b$count)),b$count/(n*w))
 }
 vals <- regular_pair(x,law)
 rmg <- NA_real_
 if(n<=4096){
  v <- histogram(x,verbose=FALSE,plot=FALSE)
  rmg <- loss(law,head(v$breaks,-1),diff(v$breaks),v$density)
 }else{
  irr <- if(requireNamespace("histogram",quietly=TRUE)) getFromNamespace("histogram.irregular","histogram") else histogram.irregular
  obj <- irr(x,grid="data",penalty="default",verbose=FALSE,plot=FALSE)
  v <- obj$H
  rmg <- if(vals[3]>=obj$lhvalue) vals[1] else loss(law,head(v$breaks,-1),diff(v$breaks),v$density)
 }
 flag <- FALSE
 wand <- tryCatch(withCallingHandlers(reg(KernSmooth::dpih(x)),warning=function(w){
    flag <<- TRUE; invokeRestart("muffleWarning")
 }),error=function(e) NA_real_)
 data.frame(id=a$id,n,rep=a$rep,seed=a$seed,oracle=a$oracle,SJ=a$sj_res,
    Scott=reg(3.5*sd(x)*n^(-1/3)),FD=reg(2*IQR(x)*n^(-1/3)),
    Wand=wand,BR=vals[1],CV=vals[2],RMG=rmg,
    Quarter=fancy_loss(quarter_hist(x,"real"),law),wand_warn=flag)
}
if(sys.nframe()==0){
 z <- merge(read.csv("sim/whole/runs.csv"),read.csv("sim/whole/follow.csv"),by="seed")
 z <- subset(z,rep<=100)
 stopifnot(nrow(z)==3300,all(z$bw_res/log(exp(1)*z$n)*z$n^(1/3)>.005),
           all(z$bw_res/log(exp(1)*z$n)*z$n^(1/3)<2),sum(z$res_fallback)==0)
 cl <- parallel::makeCluster(8)
 invisible(parallel::clusterEvalQ(cl,source("sim/whole/compare.R")$visible))
 outs <- parallel::parLapplyLB(cl,split(z,seq_len(nrow(z))),bench,chunk.size=5)
 parallel::stopCluster(cl)
 write.csv(do.call(rbind,outs),"sim/whole/hist_runs.csv",row.names=FALSE)
}

