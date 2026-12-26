# Run from splines/. Arguments: temporary directory, repetitions, seed, cores.
source("sim/methods.R")
source("sim/boundary.R")
source("sim/fancy_unbounded.R")
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
controls <- c(laws[c("Uniform","Linear","Quadratic")],stress_laws["RMG16"])
source("../oracle/sim/budget3/laws.R")
args <- commandArgs(TRUE)
out <- args[1]
reps <- as.integer(args[2])
seed <- as.integer(args[3])
cores <- as.integer(args[4])
M <- 32768L
t <- grid(M)
writeLines(c(vapply(laws, '[[', "", 1), names(controls)), file.path(out,"names"))

# Exact CDF, first moment, squared norm and sampler on the four controls.
# Smooth targets follow budget2/data.R with twice its quadrature resolution.
target <- function(k) {
  if(k>16) return(controls[[k-16]])
  g <- law(k)
  primitive <- function(h) {
    y <- h(t)
    c(0,cumsum((head(y,-1)+4*h(t[-1]-.5/M)+tail(y,-1))/(6*M)))
  }
  v <- primitive(g)
  z <- tail(v,1)
  F <- v/z
  n2 <- tail(primitive(function(x)g(x)^2),1)/z^2
  stopifnot(all(is.finite(F)), min(diff(F))>=0,
            abs(integrate(g,0,1,rel.tol=1e-9,subdivisions=2000)$value/z-1)<1e-6,
            abs(integrate(function(x)g(x)^2,0,1,rel.tol=1e-9,subdivisions=2000)$value/z^2-n2)<1e-6)
  list(cdf=splinefun(t,F),moment=splinefun(t,primitive(function(x)x*g(x))/z),
       pdf=function(x)g(x)/z,norm2=n2,
       draw=function(n)approx(F,t,runif(n),ties="ordered")$y)
}

primitive <- function(fit,t) {
  w <- diff(fit$t)
  j <- findInterval(t,fit$t,all.inside=TRUE)
  u <- t-fit$t[j]
  c(0,cumsum(w*(head(fit$y,-1)+tail(fit$y,-1))/2))[j]+u*(fit$y[j]+u*diff(fit$y)[j]/(2*w[j]))
}
hist_result <- function(h,d) {
  widths <- diff(h$t)
  c(hist_ise(h,d),length(widths),1+sum(abs(diff(widths))>1e-12))
}

run <- function(k) {
  d <- target(k)
  # Include the exact breakpoints of the step function in the CDF table.
  u <- if(k==20) sort(unique(c(t,.02,.07,.14,.44,.53,.56,.67,.77,.91))) else t
  writeBin(c(d$norm2,u,d$cdf(u)),file.path(out,sprintf("law%d",k)))
  for(n in c(100,500,2000)) {
    set.seed(seed+100000L*k+n)
    G <- 120L*min(16L,ceiling(n^(1/3)/2))
    f <- file(file.path(out,sprintf("samples%d_%d",k,n)),"wb")
    writeBin(as.double(c(reps,G)),f)
    for(i in seq_len(reps)) {
      x <- d$draw(n)
      stopifnot(length(x)==n, all(x>=0 & x<1))
      cv <- select_models(x)
      s <- cv$spline
      a <- spline_fit(x,"linear",pilot_mode="sliding")
      q <- quarter_hist(x,"unit")
      row <- c(linear_ise(s,d),linear_ise(a,d),hist_result(q,d),hist_result(cv$br,d))
      stopifnot(all(is.finite(row)),min(row)> -1e-8)
      if(i==1) {
        # Independent check against direct integration of squared differences.
        for(h in list(s,a)) {
          w <- sort(unique(c(h$t,u)))
          v <- d$pdf((head(w,-1)+tail(w,-1))/2)
          y <- approx(h$t,h$y,w)$y
          stopifnot(abs(sum(diff(w)*((head(y,-1)+tail(y,-1))/2-v)^2)-linear_ise(h,d))<1e-5)
        }
      }
      writeBin(c(x,primitive(s,grid(G)),primitive(s,grid(128)),row),f)
    }
    close(f)
  }
  k
}
ok <- parallel::mclapply(1:20,run,mc.cores=cores,mc.preschedule=FALSE)
if(!all(vapply(ok,is.numeric,TRUE))) {print(ok); quit(status=1)}
