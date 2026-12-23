# Run from splines/ with RESEARCH_DIR set. See README.md.
source("sim/jh_laws.R")
source("sim/boundary.R")
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
source("../oracle/sim/note_pilot.R")
dyn.load(commandArgs(TRUE)[1])
archive <- read.csv("sim/jh/spline_runs.csv")
B <- 100L
# Exact antiderivative of a linear spline.
primitive <- function(fit,t) {
  w <- diff(fit$t)
  j <- findInterval(t,fit$t,all.inside=TRUE)
  u <- t-fit$t[j]
  c(0,cumsum(w*(head(fit$y,-1)+tail(fit$y,-1))/2))[j] +
    u*(fit$y[j]+u*diff(fit$y)[j]/(2*w[j]))
}
trial <- function(x,law,G,ref) {
  n <- length(x)
  m <- n-ceiling(n^(5/6))
  t <- grid(G)
  bins <- pmin(1L+floor(x*G),G)
  prefix <- function(z) as.integer(c(0,cumsum(tabulate(z,G))))
  tr <- prefix(bins[seq_len(m)])
  full <- prefix(bins)
  cv <- select_models(x)$spline
  adapt <- spline_fit(x,"linear")
  raw <- c(raw_cv=linear_ise(cv,law),raw_adapt=linear_ise(adapt,law))
  stopifnot(abs(raw[1]-ref$Spline)<1e-7,abs(raw[2]-ref$linear)<1e-7)
  bw <- bw.SJ(x)
  M <- 4096L
  sj <- pilot_mass(tabulate(pmin(M,1L+floor(x*M)),M),bw)
  targets <- cbind(law$cdf(t),primitive(cv,t),primitive(adapt,t),
                   c(0,cumsum(sj))[1+t*M])
  stopifnot(max(abs(targets[G+1,]-1))<1e-8,min(apply(targets,2,diff)) > -1e-9)
  a <- .C("paired",as.integer(G),tr,full,as.double(targets),law$norm2,
          ans=double(7))$ans
  names(a) <- c("equal","warped","selected","oracle","cv","adapt","sj")
  stopifnot(min(a)>0, min(a)>=a["oracle"]-1e-9)
  if(ref$rep==1) for(i in 2:4) {
    check <- compare_paths(full/n,targets[,i],targets[,1],law$norm2)
    stopifnot(max(abs(check-c(a[i+3],a[4])))<1e-8)
  }
  c(a,raw,bw=bw)
}
run <- function(k) {
  law <- law_jh(k)
  do.call(rbind,lapply(c(100,500,2000),function(n){
    ref <- archive[archive$id==k & archive$n==n & archive$rep<=B,]
    stopifnot(identical(ref$rep,seq_len(B)))
    G <- max(128,2^ceiling(log2(4*sqrt(n))))
    set.seed(309827+100000*k+n)
    y <- t(vapply(seq_len(B),function(i) trial(law$draw(n),law,G,ref[i,]),numeric(10)))
    data.frame(id=k,n=n,rep=seq_len(B),G=G,y)
  }))
}
d <- do.call(rbind,parallel::mclapply(ids,run,mc.cores=1L))
stopifnot(is.data.frame(d),nrow(d)==length(ids)*3*B)
write.csv(d,"../oracle/sim/jh/runs.csv",row.names=FALSE)
