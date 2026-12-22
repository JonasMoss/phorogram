source("sim/jh_laws.R")
source("sim/oracle.R")
x <- read.csv("sim/jh/count_runs.csv")
b <- read.csv("sim/jh/bands.csv")
stopifnot(nrow(x)==7200)
labels <- c("Beta(4,4)","Two peaks","Quadratic","U-shaped","Truncated beta","Exponential","Broad peak","Decreasing beta","Half-normal","Local bump","Asymmetric mixture","Three peaks")
ink <- "#172F46"; green <- "#007D75"; orange <- "#C54920"; blue <- "#5361AB"
s <- do.call(rbind,lapply(split(x,list(x$id,x$n)),function(z){
  q <- function(v) quantile(v,c(.1,.5,.9),names=FALSE)
  data.frame(id=z$id[1],n=z$n[1],oracle=z$oracle[1],ours=median(z$ours),br=median(z$br),
    ours10=q(z$ours)[1],ours90=q(z$ours)[3],br10=q(z$br)[1],br90=q(z$br)[3],
    t(colMeans(z[,8:12])))
}))
write.csv(s,"sim/jh/counts.csv",row.names=FALSE)
for(n0 in unique(x$n)){
 png(sprintf("sim/jh/intensity-%d.png",n0),1700,1550,res=140)
 par(mfrow=c(4,3),mar=c(2,3,2,1),oma=c(1,1,6,1),xaxs="i",yaxs="i",family="sans",cex=1)
 for(i in seq_along(ids)){
  k <- ids[i]
  z <- subset(b,id==k & n==n0)
  u <- seq(.00001,.99999,length.out=4001)
  v <- oracle(k,u)
  top <- if(k==13) 7 else max(v,z$hi)*1.09
  plot(NA,xlim=c(0,1),ylim=c(0,top),axes=FALSE,ann=FALSE)
  abline(h=pretty(c(0,top),4),col="#E3E9EC")
  w <- as.vector(rbind(z$left,z$right))
  step <- function(a) rep(a,each=2)
  polygon(c(w,rev(w)),c(step(z$lo),rev(step(z$hi))),col="#BFE7DF",border=NA)
  lines(w,step(z$median),col=green,lwd=2.5)
  lines(u,v,col=orange,lwd=2.4)
  axis(1,at=0:4/4,mgp=c(1,.25,0),tck=0,cex.axis=.7,col=NA,col.axis=ink)
  axis(2,las=1,mgp=c(1,.35,0),tck=0,cex.axis=.7,col=NA,col.axis=ink)
  mtext(sprintf("JH %02d   %s",k,labels[i]),3,adj=0,font=2,col=ink,cex=.91,line=.4)
 }
 mtext(sprintf("Knot intensity   /   n = %s",format(n0,big.mark=",")),3,outer=TRUE,adj=0,font=2,cex=1.6,line=4,col=ink)
 mtext("Pilot median and pointwise 10th to 90th percentiles",3,outer=TRUE,adj=0,line=2.4,col=green,font=2)
 mtext("Asymptotic oracle",3,outer=TRUE,adj=.78,line=2.4,col=orange,font=2)
 mtext("200 draws per panel. Intensity before bin-count rounding. Vertical scales vary. JH 13 diverges at both endpoints and is clipped at 7.",3,outer=TRUE,adj=0,line=1,col=ink,cex=.91)
 dev.off()
}
png("sim/jh/counts.png",1750,1010,res=144)
par(mfrow=c(1,3),mar=c(2,1,2,1),oma=c(2,11,5,1),xaxs="i",yaxs="i",cex=1)
for(n0 in unique(x$n)){
 z <- subset(s,n==n0)
 y <- 13-seq_along(ids)
 plot(NA,xlim=c(0,max(z$br90,z$ours90,z$oracle)*1.08),ylim=c(.4,12.6),ann=FALSE,axes=FALSE)
 abline(v=axTicks(1),col="#DEE7EB")
 abline(h=y-.5,col="#EDF1F3")
 axis(1,tck=0,mgp=c(2,.3,0),col=NA,col.axis=ink)
 if(n0==1024) axis(2,at=y,labels=sprintf("%02d  %s",ids,labels),las=1,tck=0,mgp=c(1,.2,0),cex.axis=.82,col=NA,col.axis=ink)
 segments(z$ours10,y+.16,z$ours90,y+.16,col=green,lwd=3)
 segments(z$br10,y-.16,z$br90,y-.16,col=blue,lwd=3)
 points(z$ours,y+.16,pch=16,col=green)
 points(z$br,y-.16,pch=16,col=blue)
 segments(z$oracle,y-.32,z$oracle,y+.32,col=orange,lwd=3)
 title(paste("n =",format(n0,big.mark=",")),col.main=ink,line=.2)
}
mtext("Selected bin counts",3,outer=TRUE,adj=0,font=2,cex=1.55,line=3,col=ink)
mtext("Adaptive",3,outer=TRUE,adj=0,font=2,line=1.3,col=green)
mtext("BR",3,outer=TRUE,adj=.17,font=2,line=1.3,col=blue)
mtext("Rounded asymptotic oracle",3,outer=TRUE,adj=.34,font=2,line=1.3,col=orange)
mtext("Dots show medians. Bars span the 10th to 90th percentiles of 200 draws. Each column has its own scale.",1,outer=TRUE,col=ink,cex=.9)
dev.off()
print(subset(s,n==16384 | id==13)[,c(1:5,10:14)],digits=3)
