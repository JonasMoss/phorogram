# Read-only use of the local benchmark registry, write only the catalog here.
p <- file.path(Sys.getenv("USERPROFILE"),"Documents/research/nonparametrics/semigroup-kde/code/r-package/R")
if(length(commandArgs(TRUE)))p <- commandArgs(TRUE)[1]
for(f in list.files(p,pattern="[.]R$",full.names=TRUE)) source(f)
out <- do.call(rbind,lapply(c("bd","jh","mw"),function(s){
 t <- benchmark_collection(s)
 do.call(rbind,lapply(t$index,function(i){
  obj <- benchmark_density(i,s)
  r <- obj$labels$regularity
  q <- obj$support
  data.frame(set=s,position=i,id=obj$id,label=t$label[i],
     support=paste(q[,1],q[,2],sep=" to ",collapse="; "),
     entire_line=nrow(q)==1 && q[1,1]==-Inf && q[1,2]==Inf,
     L2=obj$l2,whole_k=r$extension_k,strict_threshold=r$threshold,
     cdf=is.function(obj$cdf),norm2=obj$squared_norm,source=t$source[i])
 }))
}))
write.csv(out,"sim/whole/benchmarks.csv",row.names=FALSE)
print(subset(out,set=="bd" & entire_line,select=c(position,id,L2,whole_k,strict_threshold,cdf,norm2)))
