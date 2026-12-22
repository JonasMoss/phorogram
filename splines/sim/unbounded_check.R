source("sim/regular_unbounded.R")
set.seed(410)
for(half in c(TRUE,FALSE)) for(i in 1:100){
  x <- rnorm(i+1)
  if(half) x <- abs(x)
  h <- runif(1,.05,1)
  z <- sparse_cells(x,h)
  lo <- if(half) 0 else min(z$index)-1
  u <- as.double(tabulate(1+floor(x/h)-lo,max(z$index)-lo+2))
  stopifnot(slope_energy(z,half)==sum(diff(u)^2-u[-1]-u[-length(u)]))
  fit <- regular_unbounded(x,if(half)"positive" else "real")
  stopifnot(abs(sum(fit$height)*fit$width-1)<1e-12,all(sparse_density(fit,x)>0))
}
stopifnot(slope_energy(sparse_cells(c(.1,.2),1),TRUE)==2)
fit <- regular_unbounded(c(-1e10,0,1,2,1e10))
stopifnot(length(fit$count)<=5,sparse_density(fit,100)==0)
for(n in c(500,5000,50000)){
 for(law in c("normal","exponential","cauchy")){
   R <- switch(law,normal=1/(4*sqrt(pi)),exponential=.5,cauchy=1/(4*pi))
   a <- replicate(100,{
     x <- switch(law,normal=rnorm(n),exponential=rexp(n),cauchy=rcauchy(n))
     fit <- regular_unbounded(x,if(law=="exponential")"positive" else "real")
     fit$width/(6/(n*R))^(1/3)
   })
   cat(n,law,round(median(a),3),"\n")
 }
}
