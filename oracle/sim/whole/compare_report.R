z <- read.csv("sim/whole/hist_runs.csv")
stopifnot(!anyNA(z), all(table(z$id,z$n)==100), nrow(z)==3300)
methods <- c("SJ","Scott","FD","Wand","BR","CV","RMG","Quarter","oracle")
a <- do.call(rbind,lapply(split(z,list(z$id,z$n)),function(d){
  do.call(rbind,lapply(methods,function(m){
    v <- d[[m]]
    r <- mean(v)/mean(d$SJ)
    data.frame(id=d$id[1],n=d$n[1],method=m,MISE=mean(v),se=sd(v)/10,
               ratio_to_sj=r,ratio_se=sd(v-r*d$SJ)/(10*mean(d$SJ)),
               delta=mean(v-d$SJ),delta_se=sd(v-d$SJ)/10)
  }))
}))
write.csv(a,"sim/whole/hist_summary.csv",row.names=FALSE)
mw <- subset(a,id!="cauchy" & method!="oracle")
med <- with(mw,tapply(ratio_to_sj,list(method,n),median))
print(round(med,3))
print(subset(mw,method!="SJ" & ratio_to_sj<1),digits=4)
print(subset(mw,method!="SJ" & abs(delta)<1.96*delta_se,select=c(id,n,method,ratio_to_sj)))
print(with(subset(a,id=="cauchy"),tapply(ratio_to_sj,list(method,n),median)),digits=3)
print(with(subset(mw,method!="SJ"),tapply(ratio_to_sj,list(id,n),min)),digits=3)
