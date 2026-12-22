source("sim/jh_laws.R")
source("sim/boundary.R")
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in c(50,100,200,500,1000,2000,5000,10000)){
  set.seed(809541+100000*k+n)
  a <- replicate(200,{
   x <- law$draw(n)
   vapply(c(.5,1,2),function(C){
    hist_ise(bin_scale_hist(x,C=C),law)
   },0)
  })
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,half=mean(a[1,]),one=mean(a[2,]),twice=mean(a[3,]),
    se_half=sd(a[1,]-a[2,])/sqrt(ncol(a)),se_twice=sd(a[3,]-a[2,])/sqrt(ncol(a)))
 }
}
s <- do.call(rbind,rows)
prev <- read.csv("sim/jh/bin_scale.csv")
stopifnot(max(abs(s$one-prev$risk[match(paste(s$id,s$n),paste(prev$id,prev$n))]))<1e-10)
write.csv(s,"sim/jh/constants.csv",row.names=FALSE)
z <- do.call(rbind,lapply(split(s,s$n),function(x){
 data.frame(n=x$n[1],half=mean(x$half)/mean(x$one),one=1,twice=mean(x$twice)/mean(x$one),
 med_half=median(x$half/x$one),med_twice=median(x$twice/x$one),
 se_half=sqrt(sum(x$se_half^2))/12,se_twice=sqrt(sum(x$se_twice^2))/12)
}))
print(z,digits=4)
print(table(s$n,apply(s[,3:5],1,which.min)))
print(colMeans(z[,2:4]))
write.csv(z,"sim/jh/constants_sizes.csv",row.names=FALSE)
