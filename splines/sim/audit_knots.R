source("sim/audit_lib.R")
source("sim/fancy_affine.R")
d <- read.csv("sim/audit/runs.csv")
rows <- list()
panel <- list()
for(i in c(27,43,55,59,67)){
 s <- names(catalog)[1+(i-1)%/%24]
 k <- 1+((i-1)%/%4)%%6
 id <- names(catalog[[s]])[k]
 law <- catalog[[s]][[k]]
 n <- 2000
 z <- d[d$id==id & d$n==n,]
 set.seed(572341+i)
 # Evaluate true f and derivative on a fixed spatial quadrature.
 lim <- switch(id,Lognormal=c(0,100),Gamma2=c(0,25),Logistic=c(-24,24),Separated=c(-10,10),Spike=c(-8,8))
 dx <- diff(lim)/40000
 x <- lim[1]+dx*(1:40000-.5)
 mix <- function(p,mu,sd){
   u <- p*dnorm(x,mu,sd)
   rbind(u,-u*(x-mu)/sd^2)
 }
 g <- switch(id,
   Lognormal=rbind(dlnorm(x),-dlnorm(x)*(1+log(x))/x),
   Gamma2=rbind(x*exp(-x),(1-x)*exp(-x)),
   Logistic=rbind(dlogis(x),dlogis(x)*(1-2*plogis(x))),
   Separated=mix(.5,-3,.6)+mix(.5,3,.6),
   Spike=mix(.85,0,1)+mix(.15,0,.08))
 f <- g[1,]
 a <- (g[2,]^2/(6*f))^(1/3)
 stopifnot(abs(sum(f)*dx-1)<1e-5,abs(sum(f*f)*dx-law$norm2)<1e-7)
 H <- sum(f*a)*dx
 fits <- replicate(nrow(z),{
   sample <- law$draw(n)
   list(Original=fancy_unbounded(sample,s),Affine=fancy_affine(sample,s))
 },simplify=FALSE)
 for(method in names(fits[[1]])){
   fs <- lapply(fits,"[[",method)
   ise <- vapply(fs,fancy_loss,0,law=law)
   if(method=="Original")stopifnot(max(abs(ise-z$Fancy))<1e-9)
   Q <- vapply(fs,function(h){
     u <- 1/(h$r*diff(h$breaks))
     c(1/h$unit,u,1/h$unit)[1+findInterval(x,h$breaks)]
   },numeric(length(x)))
   err <- colSums(f*abs(Q-a))*dx/H
   cost <- colSums(f*Q)*dx/H
   rows[[length(rows)+1]] <- data.frame(id=id,method=method,n=n,weightedL1=mean(err),
      weightedSE=sd(err)/sqrt(length(err)),meanQ=mean(cost),risk=mean(ise)*n^(2/3)/(1.5*H))
   if(method=="Original"){
     span <- switch(id,Lognormal=c(.01,3),Gamma2=c(.02,8),Logistic=c(-7,7),Separated=c(-6,6),Spike=c(-3,3))
     j <- which(x>=span[1] & x<=span[2])
     j <- j[round(seq(1,length(j),length.out=800))]
     panel[[id]] <- data.frame(x=x[j],oracle=a[j],t(apply(Q[j,],1,quantile,c(.1,.5,.9),names=FALSE)))
     names(panel[[id]])[3:5] <- c("lo","med","hi")
   }
 }
}
out <- do.call(rbind,rows)
print(out)
write.csv(out,"sim/audit/knots.csv",row.names=FALSE)
png("sim/audit/knots.png",width=1620,height=620,res=148)
par(mfrow=c(1,3),mar=c(3,3.4,2,1.2),oma=c(2,0,3,0),las=1,mgp=c(1.8,.5,0),tcl=-.2,
    col.axis="#475969",fg="#375060",cex.axis=.85)
for(id in c("Lognormal","Logistic","Separated")){
 u <- panel[[id]]
 plot(u$x,u$oracle,type="n",ylim=c(0,max(u$hi,u$oracle)*1.04),xlab="",ylab="",bty="l",main=id)
 abline(h=axTicks(2),col="#eef2f6")
 polygon(c(u$x,rev(u$x)),c(u$lo,rev(u$hi)),col="#c5e6e3",border=NA)
 lines(u$x,u$med,col="#007568",lwd=2.1)
 lines(u$x,u$oracle,col="#942f46",lwd=2.2,lty=2)
}
mtext("Where the fitted histogram puts its bins",outer=TRUE,side=3,font=2,cex=1.24,line=1.25)
mtext("Realized intensity 1 / (n^(1/3) x bin width)     |     n = 2,000     |     120 samples per density",outer=TRUE,side=3,line=.02,col="#475969",cex=.88)
par(fig=c(0,1,0,1),mar=rep(0,4),oma=rep(0,4),new=TRUE)
plot.new()
legend("bottom",c("Oracle","Median fitted intensity","10th to 90th percentiles"),col=c("#942f46","#007568","#c5e6e3"),
       lty=c(2,1,1),lwd=c(2,2,9),bty="n",horiz=TRUE,cex=1.15)
dev.off()
