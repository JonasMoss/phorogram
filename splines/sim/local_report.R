d <- read.csv("sim/jh/local_runs.csv")
stopifnot(nrow(d)==19200)
methods <- c("C1","Reg","BR","K11")
a <- do.call(rbind,lapply(split(d,list(d$id,d$n)),function(z){
 do.call(rbind,lapply(methods,function(v){
  g <- z$Local-z[[v]]
  data.frame(id=z$id[1],n=z$n[1],method=v,local=mean(z$Local),other=mean(z[[v]]),
             ratio=mean(z$Local)/mean(z[[v]]),gap=mean(g),se=sd(g)/sqrt(nrow(z)),
             blocks=z$blocks[1],bins=mean(z$localbins),c1bins=mean(z$bins),
             unsplit=mean(z$localbins==z$blocks))
 }))
}))
write.csv(a,"sim/jh/local_summary.csv",row.names=FALSE)
gm <- function(x)exp(mean(log(x)))
print(round(do.call(rbind,lapply(split(a,a$method),function(z)c(wins=sum(z$gap<0),strong=sum(z$gap< -2*z$se),loss=sum(z$gap>2*z$se),geo=gm(z$ratio),median=median(z$ratio),max=max(z$ratio)))),3))
for(key in c("n","id")){
 print(round(tapply(a$ratio,list(a[[key]],a$method),gm),3))
 print(tapply(a$gap<0,list(a[[key]],a$method),sum))
}
z <- subset(a,method=="C1")
print(round(xtabs(ratio~id+n,z),2))
print(head(z[order(-z$ratio),],8))
print(aggregate(cbind(bins,c1bins,blocks,unsplit)~n,z,mean))
png("sim/jh/local.png",width=1720,height=990,res=150)
par(mfrow=c(1,2),mar=c(3,3,3,1),oma=c(2,1,3,1),family="sans")
for(m in c("C1","BR")){
 z <- subset(a,method==m)
 plot.new()
 plot.window(c(.5,8.5),c(.5,12.5),xaxs="i",yaxs="i")
 pal <- colorRampPalette(c("#006459","#b2dfd4","#faf8f4","#f6c395","#a53018"))(201)
 for(i in seq_len(nrow(z))){
   x <- match(z$n[i],sort(unique(z$n)))
   y <- 13-match(z$id[i],sort(unique(z$id)))
   r <- z$ratio[i]
   v <- max(-1,min(1,log2(r)/.7))
   rect(x-.5,y-.5,x+.5,y+.5,col=pal[101+round(100*v)],border="white")
   text(x,y,sprintf("%.2f",r),cex=.81,col=if(abs(v)>.74)"white" else "#122735")
 }
 axis(1,1:8,c("50","100","200","500","1k","2k","5k","10k"),tick=FALSE,cex.axis=.8,line=-.6)
 axis(2,12:1,sort(unique(z$id)),tick=FALSE,las=1,line=-.55,cex.axis=.8)
 title(if(m=="C1")"Against original irregular (C = 1)" else "Against Birge-Rozenholc",cex.main=1)
 mtext("Sample size",1,1.55,cex=.8)
}
mtext("Local count rule    /    Mean ISE relative to each competitor",3,outer=TRUE,line=1,font=2)
mtext("Jones-Henderson densities by row.   Green below 1 favors local counts.   Orange above 1 favors the competitor.",1,outer=TRUE,line=.4,cex=.8)
dev.off()
