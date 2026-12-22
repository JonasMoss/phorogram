source("sim/jh_laws.R")
source("sim/quarter_hist.R")
source("sim/spline_knots.R")
old <- read.csv("sim/jh/spline_means.csv")
new <- read.csv("sim/jh/sliding_means.csv")
stopifnot(identical(old[c("id","n","Spline","KDE")],new[c("id","n","Spline","KDE")]))
families <- c("linear","exponential","quadratic")
titles <- c("Linear","Exponential linear","Quadratic")
law <- law_jh(2)
set.seed(309827+200000+1000)
x <- law$draw(1000)
xx <- seq(0,1,length.out=1001)
ink <- "#172C40"
orange <- "#C05824"
teal <- "#007975"
light <- "#DBE3E9"
png("sim/jh/spline_comparison.png",width=1560,height=1150,res=144,bg="white")
par(mfrow=c(2,3),mar=c(3,3,2.6,1),oma=c(2.3,.6,3.8,.7),mgp=c(1.6,.45,0),
    tcl=-.19,las=1,cex.axis=.89,col.axis=ink,col.main=ink,col=ink,bty="n",xaxs="i")
for(i in 1:3){
  f <- families[i]
  p <- spline_fit(x,f)
  q <- spline_fit(x,f,pilot_mode="sliding")
  plot(xx,law$pdf(xx),type="n",ylim=c(-.35,2.95),axes=FALSE,xlab="",ylab="",main=titles[i])
  abline(h=0:2,col=light)
  axis(1,at=c(0,.25,.5,.75,1),col=NA)
  axis(2,at=0:2,col=NA)
  lines(xx,law$pdf(xx),col=ink,lty=2,lwd=2)
  lines(xx,spline_density(p,xx),col=orange,lwd=2.5)
  lines(xx,spline_density(q,xx),col=teal,lwd=2.5)
  points(p$raw_t,rep(-.12,length(p$raw_t)),pch=16,col=orange,cex=.62)
  points(q$raw_t,rep(-.30,length(q$raw_t)),pch=16,col=teal,cex=.62)
}
mtext("Two peaks, one sample and three spline spaces",3,outer=TRUE,at=.5,line=2.1,font=2,cex=1.22,col=ink)
mtext("JH 2, n = 1,000, first draw     /     Dashed curve is truth. Dots mark the original grid edges.",3,outer=TRUE,line=.65,cex=.86,col=ink)
for(i in 1:3){
  f <- families[i]
  score <- function(a)as.numeric(exp(tapply(log(a[[f]]/a$Spline),a$id,mean)))
  p <- score(old)
  q <- score(new)
  z <- rev(seq_along(ids))
  plot(p,z,xlim=c(.32,8),ylim=c(.4,12.6),log="x",axes=FALSE,xlab="",ylab="",type="n")
  mtext("MISE relative to CV linear spline",3,line=.8,cex=.84,font=2,col=ink)
  axis(2,at=z,labels=paste("JH",ids),col=NA,cex.axis=.80)
  axis(1,at=c(.5,1,2,4,8),labels=c("0.5","1","2","4","8"),col=NA)
  abline(v=c(.5,2,4,8),col=light)
  abline(v=1,col=ink,lty=2)
  segments(p,z,q,z,col="#B5C2CA",lwd=2)
  points(p,z,pch=1,col=orange,lwd=2,cex=1)
  points(q,z,pch=16,col=teal,cex=.75)
}
mtext("Geometric means over eight sample sizes per density. Left of 1 favors the count rule.",1,outer=TRUE,line=1.1,cex=.83,col=ink)
par(fig=c(0,1,0,1),mar=rep(0,4),oma=rep(0,4),new=TRUE)
plot.new()
legend(.5,.49,xjust=.5,yjust=.5,legend=c("Aligned windows","Overlapping windows"),
       lwd=2.4,pch=c(1,16),col=c(orange,teal),horiz=TRUE,bty="n",cex=1.04)
dev.off()
