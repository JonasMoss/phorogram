# From the project root. Only base R and the two CSV files are needed.
z <- read.csv("paper/block-draws.csv")
stopifnot(all(table(z$s,z$n)==400),!anyDuplicated(z[c("s","n","rep")]))
small <- do.call(rbind,lapply(split(z,list(z$n,z$s)),function(v) {
  vals <- sapply(v[c("block","equal","population")],function(w)
    sprintf("%.3f (%.3f)",mean(w),sd(w)/sqrt(length(w))))
  sprintf("%s & %s & %.1f & %s \\\\",if(v$s[1]==1)"Histogram" else "Linear",
          format(v$n[1],scientific=FALSE,big.mark=","),mean(v$m),paste(vals,collapse=" & "))
}))
writeLines(as.vector(small),"paper/block-table.tex")
d <- read.csv("sim/jh/sliding_runs.csv")
stopifnot(nrow(d)==19200,all(table(d$id,d$n)==200),!anyDuplicated(d[c("id","n","rep")]))
index <- interaction(d$id,d$n)
gm <- function(x)exp(mean(log(x)))
ratio <- function(x,y) {
  u <- d[[x]]
  v <- d[[y]]
  r <- tapply(u,index,mean)/tapply(v,index,mean)
  se <- sqrt(sum(tapply(u/ave(u,index)-v/ave(v,index),index,var))/200)/length(r)
  sprintf("%.3f [%.3f, %.3f] & %d",gm(r),gm(r)*exp(-1.96*se),gm(r)*exp(1.96*se),sum(r<1))
}
tab <- sapply(c("linear_reg","linear","exponential","quadratic","histogram"),function(j){
  label <- switch(j,linear_reg="Equal linear",linear="Linear",exponential="Exponential",
                  quadratic="Quadratic",histogram="Histogram")
  sprintf("%s & %.4f & %s & %s \\\\",label,mean(d[[j]]),ratio(j,"Spline"),
          if(j=="linear_reg")"--- & ---" else ratio(j,paste0(j,"_reg")))
})
writeLines(tab,"paper/paired-table.tex")
print(colMeans(d[c("linear","linear_reg","Spline","KDE")]))
print(ratio("linear","KDE"))
a <- aggregate(cbind(linear,linear_reg,Spline)~id+n,d,mean)
a$placement <- a$linear/a$linear_reg
a$count <- a$linear_reg/a$Spline
print(gm(a$placement[a$id!=13]))
print(a[a$id==14 & a$n==100,])
teal <- "#006C70"
red <- "#A8431D"
navy <- "#19384E"
muted <- "#42566B"
pdf("paper/allocation.pdf",width=6.45,height=1.77,pointsize=10,useDingbats=FALSE)
par(mar=c(.15,.1,.1,.2),xaxs="i",yaxs="i",fg=navy,col=navy)
plot.new()
plot.window(xlim=c(-.35,1.02),ylim=c(-1.40,3.65))
x <- seq(0,1,length.out=501)
lines(x,1.82+1.6*x^2,lwd=2,col=navy)
text(-.34,2.6,expression(f(x)==3*x^2),adj=0,col=navy)
for(i in 1:3){
  y <- 2.2-i*.92
  at <- list((0:8)/8,(0:8/8)^(5/3),0:1)[[i]]
  cc <- c(teal,red,muted)[i]
  segments(0,y,1,y,col=cc)
  segments(at,y-.16,at,y+.16,lwd=1.7,col=cc)
  text(-.34,y,c("Histogram","Linear","Quadratic")[i],adj=0,col=cc,font=2)
}
text(c(0,1),-1.16,c("0","1"),col=muted,cex=.86)
dev.off()
# Show all paired cells. Place the two groups on identical log scales.
pdf("paper/paired.pdf",width=6.5,height=3.25,pointsize=10,useDingbats=FALSE)
par(mfrow=c(1,2),mar=c(2.4,2.45,1.9,.75),mgp=c(1.1,.24,0),tcl=-.18,fg=muted,col.axis=muted)
ids <- sort(unique(a$id))
lims <- range(log2(c(a$count,a$placement)))
ticks <- seq(ceiling(lims[1]),floor(lims[2]))
for (what in c("count","placement")) {
  yy <- length(ids)+1-match(a$id,ids)
  plot(NA,xlim=lims+c(-.12,.12),ylim=c(.4,12.6),axes=FALSE,xlab="",ylab="")
  abline(h=1:12,col="#E0E8ED",lwd=.75)
  abline(v=0,col=navy,lty=2)
  axis(2,at=1:12,labels=rev(ids),las=1,tick=FALSE,cex.axis=.84)
  axis(1,at=ticks,labels=2^ticks,cex.axis=.82)
  for(i in 1:12) {
    v <- a[[what]][yy==i]
    clr <- if(what=="count")teal else red
    segments(log2(min(v)),i,log2(max(v)),i,col=clr)
    points(log2(v),rep(i,8),pch=1,cex=.52,col=clr)
    points(log2(gm(v)),i,pch=18,cex=1.05,col=navy)
  }
  title(main=if(what=="count")"Equal linear / CV linear" else "Sliding linear / equal linear",
        col.main=navy,cex.main=1,line=.42)
  mtext("MISE ratio",side=1,line=1.2,cex=.78)
}
dev.off()
