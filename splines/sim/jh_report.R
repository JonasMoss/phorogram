out <- "sim/jh"
x <- read.csv(file.path(out,"runs.csv"))
stopifnot(all(table(x$id,x$n)==200),nrow(x)==7200)
s <- do.call(rbind,lapply(split(x,list(x$n,x$id)),function(z) {
  a <- as.matrix(z[,-(1:3)])
  d <- z$Ours-a
  data.frame(id=z$id[1],n=z$n[1],method=colnames(a),mise=colMeans(a),
    se=apply(a,2,sd)/sqrt(nrow(a)),delta=colMeans(d),paired_se=apply(d,2,sd)/sqrt(nrow(a)))
}))
write.csv(s,file.path(out,"summary.csv"),row.names=FALSE)
for(n0 in unique(x$n)){
  a <- as.matrix(xtabs(mise~id+method,subset(s,n==n0)))
  print(n0)
  print(round(1000*a[,c("Ours","BR","HistCV","Regular","Spline","KDE")],2))
  print(colSums(a>a[,"Ours"]))
}
print(with(s,tapply(delta<0,method,sum)))
print(subset(s,method=="BR" & abs(delta)<2*paired_se))
png(file.path(out,"br.png"),1260,830,res=135)
par(mar=c(4,3,4,1),family="sans",fg="#21384A",col.axis="#21384A")
plot.new(); plot.window(c(0,10),c(0,13))
title("Adaptive histogram error relative to BR",adj=0)
labs <- c("Beta(4,4)","Two peaks","Quadratic","U-shaped","Truncated beta","Exponential","Broad peak","Decreasing beta","Half-normal","Local bump","Asymmetric mixture","Three peaks")
for(j in 1:3){
 n0 <- sort(unique(s$n))[j]
 a <- xtabs(mise~id+method,subset(s,n==n0))
 r <- a[,"Ours"]/a[,"BR"]-1
 y <- 13-seq_along(r); u <- 3.6+2.55*(j-1)
 if(j==1) text(0,y,paste(sprintf("%02d",as.integer(rownames(a))),labs),adj=0,cex=.85)
 text(u,12.85,format(n0,big.mark=","),font=2)
 rect(u-1.22,y-.45,u+1.22,y+.45,col=ifelse(r<0,"#D1EEE7","#FBE1D4"),border=NA)
 text(u,y,sprintf("%+.1f%%",100*r),col=ifelse(r<0,"#006558","#983A18"),font=2,cex=.88)
}
mtext("Negative values favor our histogram. Each column shows sample size. 200 paired draws per cell.",1,adj=0,cex=.8)
dev.off()
