source("sim/local_hist.R")
set.seed(140)
for(t in c(0,1,8,seq(0,2000,by=.5))){
 k <- 1:30
 stopifnot(child_count(t)==which.min(k+t/(6*k^2)))
}
for(s in c("unit","positive","real"))for(n in c(1,10,100,1000,10000)){
 x <- switch(s,unit=rbeta(n,2,8),positive=rexp(n),real=rcauchy(n))
 z <- local_hist(x,s)
 stopifnot(abs(sum(z$height*z$width)-1)<1e-12,
           all(local_density(z,x)>0),all(local_density(z,z$left+z$width/2)==z$height))
 if(s!="positive"){
   w <- local_hist(if(s=="unit")1-x else -x,s)
   stopifnot(all(rev(w$count)==z$count),all(rev(w$children)==z$children))
 }
}
stopifnot(all(local_density(local_hist(c(0,1)),c(-1,0,1,2))==c(0,1,1,0)))
for(n in c(500,5000,50000))for(s in c("unit","positive","real")){
  # Exact expected integrated loss given fitted heights is evaluated by CDF.
  F <- switch(s,unit=function(t)t^3,positive=pexp,real=pnorm)
  norm2 <- switch(s,unit=9/5,positive=.5,real=1/(2*sqrt(pi)))
  C <- 1.5*switch(s,unit=2^(1/3),positive=.75/6^(1/3),
    real=integrate(function(x)dnorm(x)^(4/3)*(x^2/6)^(1/3),-Inf,Inf)$value)
  a <- replicate(200,{
    x <- switch(s,unit=runif(n)^(1/3),positive=rexp(n),real=rnorm(n))
    z <- local_hist(x,s)
    (norm2+sum(z$height*(z$count/n-2*(F(z$left+z$width)-F(z$left)))))*n^(2/3)/C
  })
  cat(n,s,round(mean(a),3),round(sd(a)/sqrt(length(a)),3),"\n")
}
