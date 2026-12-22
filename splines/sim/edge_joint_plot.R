source("sim/edge_joint_study.R")
pop <- read.csv("sim/edge_joint_population.csv")
law <- edge_laws$Shoulder
fits <- lapply(c(4,64),function(m){
  rule <- ep_rule(m)
  ep_global_moments(drop(crossprod(rule$w*law$truth(rule),rule$X)),1,rule,pseudo=0)
})
ink <- "#182F42"
red <- "#B64420"
teal <- "#007873"
gray <- "#D2DEE6"
png("sim/edge_joint.png",width=1580,height=655,res=148,bg="white")
par(mfrow=c(1,3),mar=c(3.1,3.1,2.1,.8),oma=c(2.4,.6,4.8,.5),
    las=1,col=ink,col.axis=ink,col.main=ink,mgp=c(1.6,.45,0),bty="n",tcl=-.2,
    xaxs="i",cex.axis=.91)
curves <- function(x,ylim,log,title){
  truth <- law$truth(list(x=x,y=1-x))
  plot(x,truth,type="n",ylim=ylim,axes=FALSE,log=log,xlab="",ylab="",main=title)
  at <- if(log=="x")c(0,.1,.2,.3,.4) else 0:5
  abline(h=at,col=gray)
  axis(2,at=at,col=NA)
  if(log=="x")axis(1,at=10^(-6:-3),labels=expression(10^-6,10^-5,10^-4,10^-3),col=NA) else
    axis(1,at=c(0,.25,.5,.75,1),col=NA)
  lines(x,ep_density(fits[[1]],x),col=red,lwd=2.5)
  lines(x,ep_density(fits[[2]],x),col=teal,lwd=2.5)
  lines(x,truth,col=ink,lwd=2,lty=2)
  mtext(if(log=="x")"x on log scale" else "x",1,line=1.85,cex=.85)
}
curves(seq(1e-7,1-1e-7,length.out=3001),c(0,5.5),"","Whole density")
curves(10^seq(-6,-3,length.out=400),c(0,.46),"x","First 0.1% of the interval")
s <- subset(pop,law=="Shoulder")
plot(log2(s$m),s$a,type="n",axes=FALSE,ylim=c(-.05,1.2),xlab="",ylab="",main="Fitted left power")
axis(1,at=2:6,labels=s$m,col=NA)
axis(2,at=c(0,.25,.5,.75,1),col=NA)
abline(h=c(.25,.5,.75,1),col=gray)
abline(h=0,col=ink,lty=2,lwd=2)
lines(log2(s$m),s$a,lwd=2,col=ink)
points(log2(s$m),s$a,pch=16,col=c(red,ink,ink,ink,teal),cex=1.2,xpd=NA)
text(4.8,.12,"True power = 0",cex=.88)
mtext("Number of spans",1,line=1.85,cex=.85)
mtext("An accurate density can still give the wrong endpoint power",3,outer=TRUE,line=2.6,font=2,cex=1.19)
mtext("Population likelihood for a mixture with a narrow peak near zero. No sampling noise.",3,outer=TRUE,line=1.0,cex=.91)
par(fig=c(0,1,0,1),mar=rep(0,4),oma=rep(0,4),new=TRUE)
plot.new()
legend(.5,.025,xjust=.5,yjust=.5,legend=c("Truth","Global, 4 spans","Global, 64 spans"),
       lty=c(2,1,1),lwd=2.5,col=c(ink,red,teal),horiz=TRUE,bty="n",cex=1)
dev.off()
