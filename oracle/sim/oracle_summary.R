# Run at project root after redirecting honest_oracle.cpp executable to sim/oracle_runs.csv
x <- read.csv("sim/oracle_runs.csv")
stopifnot(nrow(x)==4320,all(table(x$rep,x$n,x$model,x$grid)==1))
s <- aggregate(cbind(ise,approx,bins)~model+grid+n,x,mean)
s$scaled <- s$ise*s$n^(2/3)
write.csv(s,"sim/oracle_summary.csv",row.names=FALSE)
# Delta method SE using replicate-level influence on log means
for(m in unique(s$model)) for(g in c(.5,1,2)){
 a <- subset(x,model==m & grid==g)
 slopes <- function(y){
  z <- tapply(y,list(a$rep,a$n),identity)
  z <- matrix(as.numeric(z),120)
  b <- log(sort(unique(a$n)))
  w <- (b-mean(b))/sum((b-mean(b))^2)
  mu <- colMeans(z)
  c(sum(w*log(mu)),sd(z%*%(w/mu))/sqrt(nrow(z)))
 }
 print(c(m,g,round(c(slopes(a$ise),slopes(a$bins)),4)))
}
print(subset(s,grid==2))
png("sim/oracle_rates.png",1560,640,res=155)
par(mfrow=c(1,2),mar=c(4,4,2.6,1),mgp=c(2.5,.65,0),bty="l",col.main="#18354a")
for(loss in c(TRUE,FALSE)){
 plot(1:6,rep(1,6),log="y",ylim=if(loss)c(.00045,.05) else c(4,210),
      xaxt="n",xlab="Observations",ylab=if(loss)"Mean integrated squared error" else "Mean bins",
      main=if(loss)"Oracle error" else "Selected bin count")
 axis(1,1:6,sort(unique(x$n)),cex.axis=.85)
 cols <- c("#00786e","#bd5021")
 for(i in 1:2) for(g in c(.5,1,2)){
  a <- subset(s,model==c("linear","quadratic")[i] & grid==g)
  lines(1:6,if(loss)a$ise else a$bins,col=cols[i],lty=if(g==2)1 else if(g==1)2 else 3,lwd=2)
 }
 lines(1:6,if(loss).038*2^(-(0:5)*2/3) else 6*2^((0:5)/3),col="#445365",lwd=2)
 legend(if(loss)"bottomleft" else "topleft",c("Linear","Quadratic",if(loss)"Slope -2/3" else "Slope 1/3"),col=c(cols,"#445365"),lwd=2,bty="n",cex=.83)
}
dev.off()
