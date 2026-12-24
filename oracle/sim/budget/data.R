# Samples, laws and the spline pilot. Run from splines/ with RESEARCH_DIR set (run.sh does this).
# Arguments: output directory, seed, repetitions, ids, sample sizes (comma separated), cores.
source("sim/jh_laws.R")
a <- commandArgs(TRUE)
dir <- a[1]; seed <- as.integer(a[2]); R <- as.integer(a[3])
ks <- as.integer(strsplit(a[4],",")[[1]]); ns <- as.integer(strsplit(a[5],",")[[1]])
M <- 16384L
G <- 256L  # the pilot integral is stored on this grid
# A law from an unnormalized density: Simpson on M cells, sampled by inversion of the linear interpolant.
tab_law <- function(g) {
  t <- grid(M); y <- g(t); v <- (head(y,-1)+4*g(t[-1]-.5/M)+tail(y,-1))/(6*M); z <- sum(v)
  y2 <- y^2; n2 <- sum(head(y2,-1)+4*g(t[-1]-.5/M)^2+tail(y2,-1))/(6*M)/z^2
  F <- c(0,cumsum(v))/z; F[M+1] <- 1
  list(draw=function(n) pmin(approx(F,t,runif(n))$y,1-1e-12),F=F,norm2=n2)
}
ga <- function(x,m,s) exp(-.5*((x-m)/s)^2)/s
extra <- list(
  `101`=function(x) 1+.8*cos(4*pi*x), `102`=function(x) 1+.8*cos(4*pi*(x-1/16)),
  `103`=function(x) rep(1,length(x)), `104`=function(x) 2*x,
  # Only for the choice of the width limit, before the benchmark: the densities of slope/duel.
  `201`=function(x) 2*x, `202`=function(x) exp(-5*x), `203`=function(x) ga(x,.5,.15),
  `204`=function(x) exp(-abs(x-.5)/.1), `205`=function(x) 1+.8*cos(2*pi*x),
  `206`=function(x) 1+.8*cos(4*pi*x), `207`=function(x) .6*ga(x,.3,.12)+.4*ga(x,.72,.05),
  `208`=function(x) approx(c(0,.2,.35,.7,1),c(.3,1.8,.6,1.6,.4),x)$y)
law_of <- function(k) if(k>100) tab_law(extra[[as.character(k)]]) else {
  l <- law_jh(k); list(draw=l$draw,F=l$cdf(grid(M)),norm2=l$norm2)
}
# Exact integral of the piecewise linear pilot, as in oracle/sim/jh/paired.R.
primitive <- function(fit,t) {
  w <- diff(fit$t); j <- findInterval(t,fit$t,all.inside=TRUE); u <- t-fit$t[j]
  c(0,cumsum(w*(head(fit$y,-1)+tail(fit$y,-1))/2))[j]+u*(fit$y[j]+u*diff(fit$y)[j]/(2*w[j]))
}
run <- function(k) {
  law <- law_of(k)
  stopifnot(abs(law$F[M+1]-1)<1e-9,min(diff(law$F))>=-1e-12)
  f <- file(file.path(dir,sprintf("law_%d",k)),"wb"); writeBin(c(law$norm2,law$F),f); close(f)
  for(n in ns) {
    set.seed(seed+100000L*k+n)
    f <- file(file.path(dir,sprintf("x_%d_%d",k,n)),"wb"); writeBin(as.double(c(R,G)),f)
    for(r in seq_len(R)) {
      x <- law$draw(n); stopifnot(length(x)==n,all(x>=0&x<1))
      tm <- system.time(P <- primitive(select_models(x)$spline,grid(G)))[[3]]
      stopifnot(abs(P[G+1]-1)<1e-7,min(diff(P))>-1e-9)
      writeBin(c(x,P,tm),f)
    }
    close(f)
  }
  k
}
ok <- parallel::mclapply(ks,run,mc.cores=as.integer(a[6]),mc.preschedule=FALSE)
if(!all(vapply(ok,is.numeric,TRUE))) {print(ok); quit(status=1)}
