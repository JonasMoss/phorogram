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
  a <- replicate(nrow(z),{
   x <- law$draw(n)
   b <- balanced_hist(x,TRUE,FALSE,TRUE,K/(K+n^(1/3)))
   c(hist_ise(bin_scale_hist(x),law),hist_ise(boundary_hist(x,b,full=TRUE),law))
  })
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,eta=n^(-1/6),risk=mean(a[1,]),resolution=mean(a[2,]),scheduled=mean(z$scheduled),original=mean(z$original),
    se_resolution=sd(a[1,]-a[2,])/sqrt(nrow(z)),se_scheduled=sd(a[1,]-z$scheduled)/sqrt(nrow(z)))
 }
}
s <- do.call(rbind,rows)
stopifnot(max(abs(s$resolution-read.csv("sim/jh/single.csv")$single[match(paste(s$id,s$n),with(read.csv("sim/jh/single.csv"),paste(id,n)))]))<1e-10)
write.csv(s,"sim/jh/bin_scale.csv",row.names=FALSE)
for(i in unique(s$n)){
 z <- subset(s,n==i)
 print(round(c(i,z$eta[1],mean(z$risk)/mean(z$resolution),mean(z$risk)/mean(z$scheduled),mean(z$risk)/mean(z$original),median(z$risk/z$resolution),sum(z$risk<z$resolution)),4))
}
