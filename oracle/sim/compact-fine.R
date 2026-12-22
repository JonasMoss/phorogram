# Run at project root. C++ output is redirected to sim/compact-fine.csv.
d <- read.csv("sim/compact-fine.csv")
stopifnot(nrow(d)==160*43, all(d$G==d$n^2*d$relative),
          !anyDuplicated(d[c("rep","n","G")]))
d <- d[order(d$n,d$G,d$rep),]
summ <- do.call(rbind,lapply(split(d,list(d$n,d$G),drop=TRUE),function(v){
 stopifnot(identical(v$rep,1:160))
 n <- v$n[1]
 G <- v$G[1]
 prev <- d[d$n==n & d$G==G/2,]
 if(nrow(prev))stopifnot(identical(prev$rep,v$rep),all(prev$scaled>=v$scaled-1e-9))
 gain <- if(nrow(prev))100*(1-mean(v$scaled)/mean(prev$scaled)) else NA_real_
 data.frame(n,G,relative=G/n^2,count=mean(v$occupied),mcse=sd(v$occupied)/sqrt(160),
            ratio=mean(v$occupied)/n^(2/3),scaled=mean(v$scaled),gain)
}))
s <- summ[order(summ$n,summ$G),]
write.csv(s,"sim/compact-fine-summary.csv",row.names=FALSE)
print(subset(s,G==n | relative %in% c(.25,1,4,16)),digits=4)
for(nn in sort(unique(s$n))){
 a <- subset(d,n==nn & relative==1)
 b <- subset(d,n==nn & relative==4)
 print(c(n=nn, extra=mean(b$occupied-a$occupied),
         se=sd(b$occupied-a$occupied)/sqrt(160),saving=100*(1-mean(b$scaled)/mean(a$scaled))))
}
draw <- function(){
 par(mfrow=c(1,2),mar=c(3.15,3.9,2.25,.75),mgp=c(2.05,.48,0),tcl=-.22,
     cex=.93,fg="#34485B",col.axis="#34485B",col.lab="#233649",bty="l")
 cols <- c("#B95A1B","#127E76","#5C57A0","#203E57")
 for(k in 1:2){
   plot.new()
   plot.window(c(-8.1,4.1),if(k==1)c(.28,1.09) else c(.005,36),log=if(k==1)"" else "y")
   ticks <- if(k==1)c(.4,.6,.8,1) else c(.01,.1,1,10)
   abline(h=ticks,col="#D8E0E5",lwd=.7)
   abline(v=0,col="#8595A5",lty=3)
   axis(1,at=seq(-8,4,2),labels=c("1/256","1/64","1/16","1/4","1","4","16"),cex.axis=.9)
   axis(2,at=ticks,labels=if(k==1)ticks else c(".01",".1","1","10"),las=1,cex.axis=.9)
   title(main=if(k==1)"Occupied bins" else "MISE saved by doubling the grid",
      adj=0,line=.55,col.main="#1D3245",cex.main=1)
   title(xlab=expression(G/n^2),ylab=if(k==1)expression(bar(m)/n^{2/3}) else "Reduction from G/2 to G (%)")
   for(i in 1:4){
     z <- subset(s,n==sort(unique(s$n))[i])
     x <- log2(z$relative)
     y <- if(k==1)z$ratio else z$gain
     lines(x,y,col=cols[i],lwd=1.4,lty=i)
     if(k==1){
       err <- 2*z$mcse/z$n^(2/3)
       segments(x,y-err,x,y+err,col=cols[i])
     }
     points(x,y,col=cols[i],pch=c(1,2,4,16)[i],cex=.8,lwd=1.1)
   }
   if(k==1)legend("topleft",legend=paste("n =",sort(unique(s$n))),col=cols,
         pch=c(1,2,4,16),lty=1:4,lwd=1.2,bty="n",cex=.8)
 }
}
pdf("note/fine-grid.pdf",width=8.6,height=3.32,useDingbats=FALSE)
draw()
invisible(dev.off())
png("note/fine-grid.png",width=1720,height=664,res=200)
draw()
invisible(dev.off())
