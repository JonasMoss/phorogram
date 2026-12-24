# Samples, laws and the spline reference, in the format of ../budget/data.R. Run from splines/.
# Arguments: output directory, seed, repetitions, cores.
source("sim/methods.R"); source(Sys.getenv("LAWS","../oracle/sim/budget2/laws.R"))
a <- commandArgs(TRUE); dir <- a[1]; seed <- as.integer(a[2]); R <- as.integer(a[3])
M <- 16384L; G <- 256L
primitive <- function(fit,t) {
  w <- diff(fit$t); j <- findInterval(t,fit$t,all.inside=TRUE); u <- t-fit$t[j]
  c(0,cumsum(w*(head(fit$y,-1)+tail(fit$y,-1))/2))[j]+u*(fit$y[j]+u*diff(fit$y)[j]/(2*w[j]))
}
run <- function(k) {
  g <- law(k); t <- grid(M); simpson <- function(h) (head(h(t),-1)+4*h(t[-1]-.5/M)+tail(h(t),-1))/(6*M)
  v <- simpson(g); z <- sum(v); n2 <- sum(simpson(function(x) g(x)^2))/z^2; F <- c(0,cumsum(v))/z; F[M+1] <- 1
  stopifnot(all(is.finite(F)),min(diff(F))>=0,abs(integrate(g,0,1,rel.tol=1e-9,subdivisions=2000)$value/z-1)<1e-6)
  f <- file(file.path(dir,sprintf("law_%d",k)),"wb"); writeBin(c(n2,F),f); close(f)
  for(n in c(100,500,2000)) {
    set.seed(seed+100000L*k+n)
    f <- file(file.path(dir,sprintf("x_%d_%d",k,n)),"wb"); writeBin(as.double(c(R,G)),f)
    for(r in seq_len(R)) {
      x <- pmin(approx(F,t,runif(n),ties="ordered")$y,1-1e-12); stopifnot(length(x)==n,all(x>=0&x<1))
      P <- primitive(select_models(x)$spline,grid(G)); stopifnot(abs(P[G+1]-1)<1e-7,min(diff(P))>-1e-9)
      writeBin(c(x,P),f)
    }
    close(f)
  }
  k
}
ok <- parallel::mclapply(1:16,run,mc.cores=as.integer(a[4]),mc.preschedule=FALSE)
if(!all(vapply(ok,is.numeric,TRUE))) {print(ok); quit(status=1)}
