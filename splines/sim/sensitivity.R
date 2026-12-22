source("sim/methods.R")
n <- 16384L
reps <- 100L
res <- list()
for(name in c("Twins","Skew","Spike")) {
  law <- laws[[name]]
  set.seed(190612+1000000L*match(name,names(laws))+n)
  res[[name]] <- do.call(rbind,lapply(seq_len(reps),function(j) {
    x <- law$draw(n)
    do.call(rbind,lapply(4:18,function(k) {
      fit <- pilot(x,TRUE,k)
      data.frame(target=name,rep=j,k=k,ise=hist_ise(fit,law),pooled=hist_ise(pilot(x,TRUE,k,TRUE),law),bins=length(fit$y))
    }))
  }))
}
dat <- do.call(rbind,res)
write.csv(aggregate(cbind(ise,pooled,bins)~target+k,dat,mean),"sim/results/sensitivity.csv",row.names=FALSE)
print(round(1000*xtabs(pooled~k+target,dat)/reps,1))

