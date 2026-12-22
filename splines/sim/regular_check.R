source("sim/methods.R")
source("sim/regular_plugin.R")
set.seed(418)
for(n in c(2,3,10,50,200,500,1000,10000)) for(i in 1:100){
 x <- if(i%%2) runif(n) else rbeta(n,.8,4)
 K <- 2*max(2,round(2*n^.2))
 A <- mean(sapply(c(K,K/2),function(b){
  N <- as.numeric(tabulate(ceiling(x*b),b))
  T <- b^4/(b-1)*(sum(diff(N)^2)-2*n+N[1]+N[b])/(n*(n-1))
  (max(0,T)/6)^(1/3)
 }))
 m <- max(1,round(n^(1/3)*(A+n^(-1/6)*max(0,1-A))))
 stopifnot(length(regular_plugin(x)$y)==m)
}
for(b in 2:6) for(n in 2:5){
 t <- apply(expand.grid(rep(list(seq_len(b)),n)),1,function(x){
  N <- tabulate(x,b)
  b^4/(b-1)*(sum(diff(N)^2)-2*n+N[1]+N[b])/(n*(n-1))
 })
 v <- 2*(b^4/(b-1))^2*(6*b-8)/(b^2*n*(n-1))
 stopifnot(abs(mean(t))<1e-10,abs(mean(t^2)/v-1)<1e-10)
}
cat("800 count checks and 20 exhaustive uniform moment checks passed\n")
