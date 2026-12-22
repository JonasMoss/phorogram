source("sim/methods.R")
near <- function(x,y,tol=1e-7) stopifnot(max(abs(x-y))<tol)
set.seed(701)
x <- runif(31)
model <- select_models(x)
for(i in c(1,5,13,20,length(candidates))) {
  m <- candidates[i]
  V <- outer(x,grid(m),function(a,b) pmax(0,1-m*abs(a-b)))
  inv <- matrices[[i]]
  z <- inv%*%colMeans(V)
  loo <- sapply(seq_along(x),function(j) V[j,]%*%inv%*%colMeans(V[-j,]))
  near(model$scores[2,i],drop(t(z)%*%gram(m)%*%z)-2*mean(loo))
  H <- floor(m*x)
  near(model$scores[1,i],sum((tabulate(H+1,m)/length(x))^2)*m-
       2*mean(sapply(seq_along(H),function(j) mean(H[-j]==H[j])*m)))
}
# Explicit leave-one-out on the same discretized observations.
kd <- cosine_kde(x)
V <- cos(pi*outer((floor(x*4096)+.5)/4096,modes))

for(i in c(1,9,23,41)) {
  w <- weights[i,]
  loo <- sapply(seq_along(x),function(j) sum(w*V[j,]*colMeans(V[-j,])))
  near(kd$scores[i],sum((w*colMeans(V))^2)-2*mean(loo))
}
for(law in laws) {
  near(law$cdf(c(0,1)),c(0,1))
  near(mean(law$pdf(((1:100000)-.5)/100000)^2),law$norm2)
  x <- law$draw(4096)
  for(H in list(pilot(x),pilot(x,TRUE),pilot(x,TRUE,pooled=TRUE))) {
    near(sum(H$y*diff(H$t)),1)
    stopifnot(min(H$y)>=0,all(diff(H$t)>0))
  }
  a <- select_models(x)$spline
  near(trap(a$t,a$y),1)
  near(linear_ise(a,law),mean((approx(a$t,a$y,xout=((1:100000)-.5)/100000)$y-
    law$pdf(((1:100000)-.5)/100000))^2),1e-6)
  near(linear_ise(kd,law),mean((approx(kd$t,kd$y,xout=((1:100000)-.5)/100000)$y-
    law$pdf(((1:100000)-.5)/100000))^2),1e-6)
}
near(linear_ise(list(t=c(0,1),y=c(0,2)),laws$Linear),0)
near(hist_ise(list(t=c(0,.5,1),y=c(.5,1.5)),laws$Linear),1/12)
stopifnot(pilot(runif(1024))$k==2,pilot(runif(59049))$k==3)
cat("All checks passed.\n")

