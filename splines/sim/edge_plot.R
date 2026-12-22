source("sim/jh_laws.R")
source("sim/boundary.R")
set.seed(738294+1300000+4096)
x <- jh_sample(13,4096)
b <- balanced_hist(x,TRUE)
e <- boundary_hist(x,b)
ink <- "#132E47"
png("sim/jh/edge.png",1500,620,res=145)
par(mfrow=c(1,2),mar=c(3,2.7,2,1),oma=c(1,1,4,1),family="sans",xaxs="i",yaxs="i",fg=ink,col.axis=ink)
for(i in 1:2){
 z <- list(b,e)[[i]]
 col <- c("#AF5425","#00796D")[i]
 plot(NA,xlim=c(0,.18),ylim=c(-.55,7.5),axes=FALSE,ann=FALSE)
 rect(head(z$t,-1),0,tail(z$t,-1),z$y,col=adjustcolor(col,.18),border=col,lwd=1.7)
 segments(z$t,-.48,z$t,-.1,col=col,lwd=2)
 u <- seq(0,.18,length.out=501)
 lines(u,jh_density(13,u),col=ink,lwd=3)
 axis(1,at=seq(0,.18,.03),tck=0,mgp=c(1,.4,0))
 axis(2,at=0:7,las=1,tck=0,mgp=c(1,.4,0))
 mtext(sprintf("%s   /   %d bins in total",c("Original pilot","Boundary correction")[i],length(z$y)),3,adj=0,font=2,col=col)
}
mtext("JH 13    /    The first peak",3,outer=TRUE,line=2,adj=0,font=2,col=ink,cex=1.45)
mtext("First fresh draw at n = 4,096. Dark curve shows the true density. Ticks mark bin boundaries.",3,outer=TRUE,line=.55,adj=0,col=ink)
dev.off()
