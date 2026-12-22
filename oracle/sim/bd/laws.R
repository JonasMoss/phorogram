# Berlinet--Devroye numbering in Mildenberger & Weinert (2012).
# Parameters follow the local semigroup-kde reference, verified in check.R.
bd_ids <- c(4,5,6,7,10,11,21:24)
bd_law <- function(id){
 if(id>=21){
   a <- switch(as.character(id),
      "21"=list(w=c(1,2)/3,mu=c(-20,0),sd=c(.25,1)),
      "22"=list(w=c(.75,.25),mu=c(0,1.5),sd=c(1,1/3)),
      "23"=list(w=c(.5,rep(.1,5)),mu=c(0,(-2:2)/2),sd=c(1,rep(.1,5))),
      "24"=list(w=2^(5:0)/63,mu=c(-31,17,41,53,59,62)/21,sd=2^(5:0)/63))
   m <- gauss_mix(a$w,a$mu,a$sd)
   m$d <- function(x)Reduce("+",lapply(seq_along(a$w),function(i)a$w[i]*dnorm(x,a$mu[i],a$sd[i])))
   return(m)
 }
 switch(as.character(id),
  "4"=list(draw=function(n)rexp(n)*sample(c(-1,1),n,TRUE),cdf=function(x)
   ifelse(x<0,.5*exp(x),1-.5*exp(-x)),d=function(x).5*exp(-abs(x)),norm2=.25),
  "5"=list(draw=rlogis,cdf=plogis,d=dlogis,norm2=1/6),
  "6"=list(draw=rcauchy,cdf=pcauchy,d=dcauchy,norm2=1/(2*pi)),
  "7"=list(draw=function(n)-log(rexp(n)),cdf=function(x)exp(-exp(-x)),
   d=function(x)exp(-x-exp(-x)),norm2=.25),
  "10"=list(draw=function(n)(runif(n)^(-2)-1)*sample(c(-1,1),n,TRUE),
      cdf=function(x).5+.5*sign(x)*(1-1/sqrt(1+abs(x))),
      d=function(x).25*(1+abs(x))^(-1.5),norm2=1/16),
  "11"=list(draw=rnorm,cdf=pnorm,d=dnorm,norm2=1/(2*sqrt(pi))))
}
