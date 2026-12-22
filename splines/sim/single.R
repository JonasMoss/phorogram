source("sim/jh_laws.R")
source("sim/boundary.R")
saved <- read.csv("sim/jh/spacing_runs.csv")
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in unique(saved$n)){
  z <- saved[saved$id==k & saved$n==n,]
  set.seed(809541+100000*k+n)
  K <- 2*max(2,round(2*n^.2))
  eta <- K/(K+n^(1/3))
  z$single <- replicate(nrow(z),{
   x <- law$draw(n)
   a <- balanced_hist(x,TRUE,FALSE,TRUE,eta)
   stopifnot(length(a$q)==K)
   hist_ise(boundary_hist(x,a,full=TRUE),law)
  })
  z$eta <- eta
  rows[[length(rows)+1]] <- z
 }
}
x <- do.call(rbind,rows)
s <- do.call(rbind,lapply(split(x,list(x$id,x$n)),function(z){
 a <- z$single-z$scheduled; b <- z$raw-z$scheduled
 data.frame(id=z$id[1],n=z$n[1],eta=z$eta[1],scheduled=mean(z$scheduled),log_only=mean(z$raw),single=mean(z$single),
  log_se=sd(b)/sqrt(nrow(z)),single_se=sd(a)/sqrt(nrow(z)))
}))
write.csv(s,"sim/jh/single.csv",row.names=FALSE)
for(i in unique(s$n)){
 z <- subset(s,n==i)
 print(round(c(i,z$eta[1],mean(z$log_only)/mean(z$scheduled),mean(z$single)/mean(z$scheduled),median(z$single/z$scheduled),sum(z$single<z$scheduled)),4))
}
