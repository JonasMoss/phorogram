source("sim/jh_laws.R")
source("sim/local_hist.R")
d <- read.csv("sim/jh/gain_runs.csv")
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in unique(d$n)){
  z <- d[d$id==k & d$n==n,]
  stopifnot(identical(z$rep,1:200))
  set.seed(309827+100000*k+n)
  a <- t(vapply(z$bins,function(m){
   x <- law$draw(n)
   f <- local_hist(x,"unit")
   p <- law$cdf(f$left+f$width)-law$cdf(f$left)
   loss <- law$norm2+sum(f$height*(f$height*f$width-2*p))
   # Independent dense reconstruction, including empty pilot blocks.
   b <- f$b
   N <- tabulate(1+floor(b*x),b)
   D <- diff(N)^2
   S <- N[-1]+N[-b]
   T <- (c(0,D)+c(D,0))/pmax(1,c(0,S)+c(S,0))
   j <- 1:(ceiling((n/3)^(1/3))+1)
   l <- vapply(T,function(t) which.min(j+t/(6*j^2)),1L)
   knots <- c(0,(rep(0:(b-1),l)+sequence(l)/rep(l,l))/b)
   stopifnot(abs(sum(f$height*f$width)-1)<1e-10,
             abs(hist_ise(hist_fit(x,knots),law)-loss)<1e-8)
   c(Local=loss,localbins=sum(l),blocks=b,check=hist_ise(hist_fit(x,grid(m)),law))
  },numeric(4)))
  stopifnot(all(abs(a[,"check"]-z$Matched)<1e-9),all(is.finite(a)))
  rows[[length(rows)+1]] <- cbind(z,a[,1:3])
 }
 cat(k,"done\n")
}
write.csv(do.call(rbind,rows),"sim/jh/local_runs.csv",row.names=FALSE)
