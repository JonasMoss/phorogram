source("sim/audit_lib.R")
source("sim/fancy_affine.R")
source("sim/quarter_hist.R")
n <- 2000
Q <- function(h,x){
 a <- 1/(h$r*diff(h$breaks))
 c(1/h$unit,a,1/h$unit)[1+findInterval(x,h$breaks)]
}
png("sim/quarter/knots.png",width=1520,height=590,res=155)
par(mfrow=c(1,2),mar=c(3,3.5,2,1.2),oma=c(2,0,3,0),las=1,mgp=c(1.8,.5,0),tcl=-.2,
    col.axis="#475969",fg="#375060",cex.axis=.85)
for(id in c("Separated","Spike")){
  sep <- id=="Separated"
  set.seed(572341+if(sep)59 else 67)
  x <- if(sep)seq(-6,6,length.out=1201) else seq(-.6,.6,length.out=1201)
  mix <- function(p,mu,s){
    f <- p*dnorm(x,mu,s)
    rbind(f,-f*(x-mu)/s^2)
  }
  g <- if(sep)mix(.5,-3,.6)+mix(.5,3,.6) else mix(.85,0,1)+mix(.15,0,.08)
  oracle <- (g[2,]^2/(6*g[1,]))^(1/3)
  y <- replicate(120,{
    v <- catalog$real[[id]]$draw(n)
    cbind(Q(fancy_affine(v),x),Q(quarter_hist(v,"real",rule="binomial"),x))
  })
  avg <- apply(y,c(1,2),mean)
  plot(x,oracle,type="n",ylim=c(0,1.07*max(oracle,avg)),xlab="",ylab="",bty="l",
       main=if(sep)"Separated modes" else "Narrow spike (central region)")
  abline(h=axTicks(2),col="#eef2f6")
  lines(x,oracle,col="#44405f",lwd=2,lty=2)
  lines(x,avg[,1],col="#c26534",lwd=2)
  lines(x,avg[,2],col="#00786e",lwd=2.5)
}
mtext("How local refinement changes knot intensity",outer=TRUE,side=3,font=2,cex=1.2,line=1.25)
mtext("Mean realized intensity over 120 samples of 2,000 observations",outer=TRUE,side=3,line=.02,col="#475969",cex=.88)
par(fig=c(0,1,0,1),mar=rep(0,4),oma=rep(0,4),new=TRUE)
plot.new()
legend("bottom",c("Oracle","Original affine pilot","Local refinement"),col=c("#44405f","#c26534","#00786e"),
       lty=c(2,1,1),lwd=c(2,2,2.5),bty="n",horiz=TRUE,cex=1.05)
dev.off()
