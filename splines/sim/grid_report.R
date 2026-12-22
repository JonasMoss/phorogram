x <- read.csv("sim/jh/grid_runs.csv")
stopifnot(nrow(x)==19200,all(table(x$id,x$n)==200))
methods <- names(x)[4:12]
s <- do.call(rbind,lapply(split(x,list(x$id,x$n)),function(z){
 a <- as.matrix(z[,methods])
 se <- function(v) apply(v,2,sd)/sqrt(nrow(v))
 data.frame(id=z$id[1],n=z$n[1],method=methods,mise=colMeans(a),se=se(a),
   minus_BR=colMeans(a-z$BR),paired_se=se(a-z$BR),minus_full=colMeans(a-z$full),full_se=se(a-z$full))
}))
write.csv(s,"sim/jh/grid_summary.csv",row.names=FALSE)
sizes <- sort(unique(x$n))
summary_grid <- do.call(rbind,lapply(sizes,function(n0){
 a <- xtabs(mise~id+method,subset(s,n==n0))[,methods]
 ratio <- a/a[,"BR"]
 data.frame(n=n0,method=methods,mean=colMeans(a),median_ratio=apply(ratio,2,median),
  wins=colSums(ratio<1),vs_full=colSums(a<a[,"full"]))
}))
write.csv(summary_grid,"sim/jh/grid.csv",row.names=FALSE)
for(key in c("median_ratio","wins","mean")){
 v <- xtabs(reformulate(c("n","method"),key),summary_grid)
 print(round(v[,methods],3))
}
print(subset(summary_grid,method=="shrink"))
png("sim/jh/grid.png",1440,810,res=144)
ink <- "#172F46"
par(mar=c(4,4,6,1),xaxs="i",yaxs="i",family="sans",fg=ink,col.axis=ink)
cols <- c("#A85A32","#637493","#00796C","#754CBC")
m <- c("original","off","full","shrink")
v <- xtabs(median_ratio~n+method,summary_grid)[,m]
plot(NA,xlim=range(log10(sizes))+c(-.05,.05),ylim=c(.65,max(v)*1.06),log="y",axes=FALSE,ann=FALSE)
ticks <- c(.7,.8,1,1.25,1.5,2,2.5,3,3.5)
abline(h=ticks,col="#E5EAF0")
abline(h=1,col=ink,lty=2)
axis(1,log10(sizes),format(sizes,big.mark=",",trim=TRUE),tck=0,mgp=c(2,.5,0),col=NA)
axis(2,at=ticks,labels=ticks,tck=0,las=1,mgp=c(2,.4,0),col=NA)
for(j in 1:4) lines(log10(sizes),v[,j],col=cols[j],type="o",pch=c(16,17,15,1)[j],lwd=2.5)
mtext("Histogram error relative to BR",3,adj=0,font=2,cex=1.55,line=4,col=ink)
mtext("Median MISE ratio across 12 densities. Below 1 favors the pilot histogram. Both axes use log scales.",3,adj=0,line=2.5,col=ink)
for(j in 1:4) mtext(c("Original","No test","Full pilot","Full + shrinkage")[j],3,adj=(j-1)/3,line=.75,font=2,col=cols[j])
mtext("Sample size",1,line=2,col=ink)
dev.off()
