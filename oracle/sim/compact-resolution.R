# From the project root after running compact-resolution.cpp.
d <- read.csv("sim/compact-resolution.csv")
stopifnot(nrow(d)==160*(12+11+9+9),all(d$n==d$r^3),all(d$G==d$r*d$q),
          !anyDuplicated(d[c("rep","n","q")]),all(d$occupied==d$bins))
d$ratio <- d$occupied/d$r
d$thin <- d$small/d$bins
d <- d[order(d$n,d$rep,d$q),]
stopifnot(all(vapply(split(d$scaled,list(d$n,d$rep)),function(v)
    all(diff(v)<=1e-9),TRUE)))
s <- do.call(rbind,lapply(split(d,list(d$n,d$q),drop=TRUE),function(v){
  stopifnot(identical(v$rep,1:160))
  y <- v[c("occupied","ratio","scaled","bias","thin","small_length")]
  err <- vapply(y,sd,0)/sqrt(nrow(v))
  data.frame(n=v$n[1],q=v$q[1],G=v$G[1],t(colMeans(y)),
             t(setNames(err,paste0("se_",names(y)))))
}))
s <- s[order(s$n,s$q),]
write.csv(s,"sim/compact-resolution-summary.csv",row.names=FALSE)
v <- subset(d,n==4096)
a <- subset(v,q==256)
b <- subset(v,q==2048)
stopifnot(identical(a$rep,b$rep))
print(subset(s,n==4096 & q %in% c(8,32,128,256,512,2048)),digits=5)
print(c(extra=mean(b$bins-a$bins),se=sd(b$bins-a$bins)/sqrt(160),
        reduction=1-mean(b$scaled)/mean(a$scaled),
        se_reduction=sd(b$scaled-mean(b$scaled)/mean(a$scaled)*a$scaled)/
           (mean(a$scaled)*sqrt(160))))

draw <- function(){
 par(mfrow=c(1,2),mar=c(3.6,4,2.55,1.1),mgp=c(2.35,.54,0),tcl=-.24,
     cex=.96,fg="#34485B",col.axis="#34485B",col.lab="#243C50",bty="l")
 palette <- c("#C75F1C","#007F78","#5551A3","#283947")
 for(k in 1:2){
   yl <- if(k==1)c(.65,5.15) else c(.12,.435)
   plot.new()
   plot.window(xlim=c(.9,12.1),ylim=yl,xaxs="i",yaxs="i")
   ticks <- if(k==1)1:5 else seq(.15,.40,.05)
   abline(h=ticks,col="#E1E7EC",lwd=.8)
   axis(1,at=c(1,3,5,7,9,11),labels=2^c(1,3,5,7,9,11),cex.axis=.92)
   axis(2,at=ticks,las=1,cex.axis=.9)
   title(main=if(k==1)"Occupied bins" else "Mean integrated squared error",
         line=.7,col.main="#152F46",cex.main=1.05,adj=0)
   title(xlab=expression(q==G/n^{1/3}),
         ylab=if(k==1)expression(bar(m)/n^{1/3}) else expression(n^{2/3}~MISE))
   for(i in 1:4){
     g <- subset(s,n==sort(unique(s$n))[i])
     x <- log2(g$q)
     y <- if(k==1)g$ratio else g$scaled
     e <- if(k==1)g$se_ratio else g$se_scaled
     lines(x,y,col=palette[i],lwd=1.5,lty=c(1,1,2,3)[i])
     segments(x,y-2*e,x,y+2*e,col=palette[i],lwd=.9)
     points(x,y,col=palette[i],pch=c(1,2,4,16)[i],cex=.83,lwd=1.2)
   }
   if(k==1)legend("topleft",legend=paste("n =",sort(unique(s$n))),
      col=palette,pch=c(1,2,4,16),lty=c(1,1,2,3),lwd=1.5,bty="n",cex=.8)
 }
}
pdf("note/compact-grid.pdf",width=8.6,height=3.65,useDingbats=FALSE)
draw()
invisible(dev.off())
png("note/compact-grid.png",width=1720,height=730,res=200)
draw()
invisible(dev.off())
