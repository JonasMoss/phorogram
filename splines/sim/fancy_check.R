source("sim/boundary.R")
source("sim/fancy_unbounded.R")
set.seed(118)
check <- function(x,s,unit=NULL,center=NULL){
 f <- fancy_unbounded(x,s,unit,center)
 stopifnot(abs(sum(f$y*diff(f$t))*f$unit+sum(f$tail_y)*f$unit/f$r-1)<1e-10,
  all(fancy_density(f,x)>0),s!="positive" || fancy_density(f,-1)==0)
 f
}
invisible(check(c(-1e10,-1,0,1,1e10),"real",1,0))
invisible(check(c(0,1,2,10),"positive",1))
invisible(check(c(50,100),"positive",1))
for(n in c(500,5000,50000))for(law in c("normal","exponential","cauchy")){
 G <- switch(law,normal=pnorm,exponential=pexp,cauchy=pcauchy)
 norm <- switch(law,normal=1/(2*sqrt(pi)),exponential=.5,cauchy=1/(2*pi))
 C <- 1.5/6^(1/3)*switch(law,exponential=.75,normal=integrate(function(x)dnorm(x)^(4/3)*abs(x)^(2/3),-Inf,Inf)$value,cauchy=integrate(function(x)dcauchy(x)^(4/3)*abs(2*x/(1+x*x))^(2/3),-Inf,Inf)$value)
 a <- replicate(100,{
  x <- switch(law,normal=rnorm(n),exponential=rexp(n),cauchy=rcauchy(n))
  f <- check(x,if(law=="exponential")"positive" else "real")
  j <- f$tail_index
  l <- f$center+f$unit*(ifelse(j<0,f$lo,f$hi)+j/f$r)
  p <- c(diff(G(f$breaks)),G(l+f$unit/f$r)-G(l))
  y <- c(f$y,f$tail_y)
  w <- c(diff(f$breaks),rep(f$unit/f$r,length(j)))
  (norm+sum(y*(w*y-2*p)))*n^(2/3)/C
 })
 cat(n,law,mean(a),sd(a)/10,"\n")
}
