source("sim/jh_laws.R")
source("sim/boundary.R")
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
set.seed(1280)
fits <- list(banked=quarter_hist,
             linear=function(x)spline_fit(x,"linear",pilot_mode="sliding"),
             exponential=function(x)spline_fit(x,"exponential",pilot_mode="sliding"),
             quadratic=function(x)spline_fit(x,"quadratic",pilot_mode="sliding"),
             joint_cv_br=select_models)
timing <- lapply(c(100,1000,10000),function(n){
  draws <- lapply(rep(ids,10),function(k)jh_sample(k,n))
  elapsed <- function(f){
    invisible(lapply(draws[1:12],f))
    median(replicate(3,system.time(for(x in draws)invisible(f(x)))[["elapsed"]]))*1000/length(draws)
  }
  c(n=n,vapply(fits,elapsed,0))
})
print(round(do.call(rbind,timing),3))
