source("sim/whole/study.R")
if(length(commandArgs(TRUE))) dyn.load(commandArgs(TRUE)[1])
set.seed(6773)
for(n in c(20,1000,65536)){
  x <- c(rnorm(n-1),-80)
  auto <- whole_hist(x)
  stopifnot(identical(auto$bandwidth,stats::bw.SJ(x)),
            identical(auto,whole_hist(x,bandwidth=stats::bw.SJ(x))))
}
set.seed(3051)
for(i in 1:100){
 x <- c(rt(48,df=1),runif(2,-4,4))
 g <- line_grid(x,M=3,k=9)
 b <- runif(1,.03,.55)
 P <- line_mass(x,g,b)
 # Independent direct sum of rounded displacement probabilities.
 mid <- (floor(x/g$step)+.5)*g$step
 direct <- rowMeans(vapply(mid,function(v)diff(pnorm(g$t,v,b)),numeric(length(g$t)-1)))
 stopifnot(max(abs(diff(P)-direct))<1e-12)
 for(Q in list(P,pnorm(g$t))){
  a <- line_path(g,Q)
  ref <- line_path(g,Q,fast=FALSE)
  stopifnot(abs(loss(g,Q,a)-loss(g,Q,ref))<1e-10)
 }
 fit <- whole_hist(x,bandwidth=b,M=3,k=9)
 z <- rbind(fit$core,fit$tail)
 actual <- vapply(seq_len(nrow(z)),function(j)sum(x>=z$left[j] & x<z$right[j]),0)
 stopifnot(all(actual==z$count),sum(actual)==length(x),
           abs(sum((z$right-z$left)*z$height)-1)<1e-10)
 if(i<=10){
  risk <- constant(g,laws[[1]])+loss(g,pnorm(g$t),line_path(g,P))
  mass <- pnorm(z$right)-pnorm(z$left)
  stopifnot(abs(risk-1/(2*sqrt(pi))-sum(z$height*(z$count/length(x)-2*mass)))<1e-10)
 }
}
# Compare every partition of an eight-cell grid.
for(i in 1:30){
 x <- rnorm(50)
 g <- line_grid(x,M=1,k=4)
 Q <- line_mass(x,g,.2)
 v <- sapply(0:127,function(mask){
  ix <- c(1,1+which(as.logical(intToBits(mask)[1:7])),9)
  loss(g,Q,ix)
 })
 stopifnot(abs(min(v)-loss(g,Q,line_path(g,Q)))<1e-10)
}
print("Whole-line checks passed")
