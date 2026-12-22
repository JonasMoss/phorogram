x <- read.csv("sim/jh/default_runs.csv")
stopifnot(nrow(x)==19200,all(table(x$id,x$n)==200))
s <- do.call(rbind,lapply(split(x,list(x$id,x$n)),function(z){
 a <- as.matrix(z[,4:10])
 d <- z$C1-a
 data.frame(id=z$id[1],n=z$n[1],method=colnames(a),mise=colMeans(a),delta=colMeans(d),se=apply(d,2,sd)/sqrt(nrow(z)))
}))
write.csv(s,"sim/jh/default_summary.csv",row.names=FALSE)
o <- do.call(rbind,lapply(split(s,list(s$n,s$method)),function(z){
 data.frame(n=z$n[1],method=z$method[1],mean=mean(z$mise),ratio=1+sum(z$delta)/sum(z$mise),
 median=median(1+z$delta/z$mise),wins=sum(z$delta<0),clear=sum(z$delta < -2*z$se))
}))
write.csv(o,"sim/jh/default_sizes.csv",row.names=FALSE)
print(subset(o,method %in% c("BR","Dense")),digits=4)
print(aggregate(cbind(wins,clear)~method,o,sum))
print(round(xtabs(ratio~n+method,o),3))
print(aggregate(delta~id,subset(s,method=="Dense"),function(y)sum(y<0)))
print(max(x$dense_bins))
