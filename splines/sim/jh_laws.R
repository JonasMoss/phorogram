source("sim/methods.R")
source("sim/balanced.R")
source(file.path(Sys.getenv("RESEARCH_DIR","../../../research"),"nonparametrics/semigroup-kde/code/r-package/R/jones_henderson.R"))
out <- "sim/jh"
dir.create(out,showWarnings=FALSE)
ids <- c(1:4,6:9,11:14)
# Cellwise Simpson integration, aligned with all polynomial breakpoints.
law_jh <- function(k) {
  force(k)
  f <- function(x) jh_density(k,x)
  t <- grid(12288)
  mid <- t[-1]-diff(t)/2
  primitive <- function(g) {
    y <- g(t)
    splinefun(t,c(0,cumsum(diff(t)*(head(y,-1)+4*g(mid)+tail(y,-1))/6)))
  }
  law <- list(draw=function(n) jh_sample(k,n),pdf=f,cdf=primitive(f),
    moment=primitive(function(x)x*f(x)),norm2=primitive(function(x) f(x)^2)(1))
  check <- function(g,G) for(v in c(.163,.533,.879,1))
    stopifnot(abs(integrate(g,0,v,rel.tol=1e-10)$value-G(v))<1e-9)
  check(f,law$cdf)
  check(function(x)x*f(x),law$moment)
  check(function(x)f(x)^2,primitive(function(x) f(x)^2))
  stopifnot(abs(law$cdf(1)-1)<1e-10)
  law
}
