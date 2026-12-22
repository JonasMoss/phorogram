x <- read.csv("sim/jh/spacing_runs.csv")
stopifnot(nrow(x)==19200,all(table(x$id,x$n)==200))
s <- do.call(rbind,lapply(split(x,list(x$id,x$n)),function(z){
  d <- z$selected-z$scheduled
  data.frame(id=z$id[1],n=z$n[1],t(colMeans(z[,4:10])),delta=mean(d),se=sd(d)/sqrt(nrow(z)))
}))
write.csv(s,"sim/jh/spacing.csv",row.names=FALSE)
a <- do.call(rbind,lapply(split(s,s$n),function(z){
  data.frame(n=z$n[1],t(colMeans(z[,3:9])),noise_ratio=median(z$noise/z$scheduled),wins=sum(z$selected<z$scheduled),
    ratio=median(z$selected/z$scheduled),sched_vs_original=median(z$scheduled/z$original))
}))
write.csv(a,"sim/jh/spacing_sizes.csv",row.names=FALSE)
print(a,digits=3)
