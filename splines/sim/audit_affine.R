source("sim/audit_lib.R")
source("sim/fancy_affine.R")
d <- read.csv("sim/audit/runs.csv")
out <- list()
for(i in 25:72){
 s <- names(catalog)[1+(i-1)%/%24]
 k <- 1+((i-1)%/%4)%%6
 id <- names(catalog[[s]])[k]
 law <- catalog[[s]][[k]]
 n <- c(100,500,2000,10000)[1+(i-1)%%4]
 z <- d[d$id==id & d$n==n,]
 set.seed(572341+i)
 err <- replicate(nrow(z),{
   x <- law$draw(n)
   a <- fancy_affine(x,s)
   stopifnot(all(fancy_density(a,x)>0))
   c(fancy_loss(fancy_unbounded(x,s),law),fancy_loss(a,law))
 })
 stopifnot(max(abs(err[1,]-z$Fancy))<1e-10)
 v <- err[2,]
 out[[length(out)+1]] <- data.frame(id=id,s=s,n=n,affine=mean(v),original=mean(z$Fancy),
    ratio=mean(v)/mean(z$Fancy),vsWand=mean(v)/mean(z$Wand),vsReg=mean(v)/mean(z$Reg),
    gap=mean(v-z$Fancy),se=sd(v-z$Fancy)/sqrt(nrow(z)))
}
tab <- do.call(rbind,out)
write.csv(tab,"sim/audit/affine.csv",row.names=FALSE)
print(aggregate(cbind(ratio,vsWand,vsReg)~s,tab,function(x)exp(mean(log(x)))))
print(subset(tab,ratio<.9 | ratio>1.1))
# Test both sparse tails and core bins. Query away from breakpoints.
set.seed(48291)
for(s in c("real","positive"))for(n in c(500,501))for(i in 1:50){
 x <- if(s=="real")rt(n,3) else rexp(n)
 x[1:2] <- c(if(s=="real")-101 else 100,110)
 a <- fancy_affine(x,s)
 u <- c(runif(100,-10,10),x[1:2])
 for(scale in c(1e-6,1,1.15,1e6)){
   b <- if(s=="real") scale*20.37 else 0
   h <- fancy_affine(scale*x+b,s)
   stopifnot(identical(a$tail_index,h$tail_index),length(a$y)==length(h$y),
             max(abs(a$breaks-(h$breaks-b)/scale))<1e-9,
             max(abs(fancy_density(a,u)-scale*fancy_density(h,scale*u+b)))<1e-9)
 }
}
cat("Affine checks passed\n")
