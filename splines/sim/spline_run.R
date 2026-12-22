# Paired comparison on the existing Jones-Henderson draws. Run from repo root.
source("sim/jh_laws.R")
source("sim/boundary.R")
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
z <- read.csv("sim/jh/gain_runs.csv")
families <- c("histogram","linear","exponential","quadratic")
mode <- match.arg(Sys.getenv("PILOT_MODE","aligned"),c("aligned","sliding"))
prefix <- if(mode=="aligned")"spline" else "sliding"
gauss <- function(k){
  i <- seq_len(k-1)
  A <- matrix(0,k,k)
  A[cbind(i,i+1)] <- i/sqrt(4*i^2-1)
  E <- eigen(A+t(A),symmetric=TRUE)
  list(x=(E$values+1)/2,w=E$vectors[1,]^2)
}
g <- gauss(16)
gcheck <- gauss(32)
loss <- function(fit,law,rule=g){
  t <- sort(unique(c(fit$t,1/4,1/3,1/2,2/3,3/4)))
  h <- diff(t)
  x <- as.vector(t[-length(t)]+outer(h,rule$x))
  sum(outer(h,rule$w)*(spline_density(fit,x)-law$pdf(x))^2)
}
evaluate <- function(x,law,family,check){
  fit <- spline_fit(x,family,pilot_mode=mode)
  m <- length(fit$raw_t)-1
  # Equal spacing in the coordinate of the spline.
  reg <- spline_fit(x,family,knots=spline_inverse(grid(m),family))
  a <- loss(fit,law)
  b <- loss(reg,law)
  if(check){
    stopifnot(abs(a-loss(fit,law,gcheck))<1e-9,abs(b-loss(reg,law,gcheck))<1e-9)
    if(family=="linear")stopifnot(abs(a-linear_ise(fit,law))<1e-7)
  }
  setNames(c(a,b,m,mean(fit$pilot$multiplier>1)),paste0(family,c("","_reg","_m","_refine")))
}
run_law <- function(k){
  law <- law_jh(k)
  rows <- list()
  for(n in unique(z$n)){
    d <- z[z$id==k & z$n==n,]
    stopifnot(all(d$rep==seq_len(nrow(d))))
    set.seed(309827+100000*k+n)
    a <- lapply(seq_len(nrow(d)),function(i){
      x <- law$draw(n)
      stopifnot(abs(hist_ise(hist_fit(x,grid(d$bins[i])),law)-d$Matched[i])<1e-9)
      c(banked=hist_ise(quarter_hist(x),law),
        unlist(lapply(families,function(f)evaluate(x,law,f,i==1))))
    })
    rows[[length(rows)+1]] <- cbind(d[,c("id","n","rep","Spline","KDE","BR","Reg")],do.call(rbind,a))
  }
  cat("Completed JH",k,"\n")
  do.call(rbind,rows)
}
runs <- do.call(rbind,lapply(ids,run_law))
write.csv(runs,paste0("sim/jh/",prefix,"_runs.csv"),row.names=FALSE)
