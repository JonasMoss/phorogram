source("sim/jh_laws.R")
source("sim/local_hist.R")
d <- read.csv("sim/jh/local_runs.csv")
out <- list()
for(k in c(1,2,14)){
 law <- law_jh(k)
 for(n in switch(as.character(k),"1"=50,"2"=1000,"14"=c(500,10000))){
  z <- d[d$id==k & d$n==n,]
  b0 <- z$blocks[1]
  for(b in max(2,b0-1):(b0+2)){
   set.seed(309827+100000*k+n)
   a <- replicate(200,{
    f <- local_hist(law$draw(n),"unit",b=b)
    p <- law$cdf(f$left+f$width)-law$cdf(f$left)
    law$norm2+sum(f$height*(f$height*f$width-2*p))
   })
   if(b==b0) stopifnot(max(abs(a-z$Local))<1e-9)
   out[[length(out)+1]] <- data.frame(id=k,n=n,b=b,default=b==b0,spread=diff(range(diff(law$cdf(grid(b))))),mise=mean(a),ratio=mean(a)/mean(z$C1))
  }
 }
}
z <- do.call(rbind,out)
print(z)
write.csv(z,"sim/jh/local_alignment.csv",row.names=FALSE)
