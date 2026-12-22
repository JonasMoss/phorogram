path <- "sim/audit/"
d <- read.csv(paste0(path,"runs.csv"))
stopifnot(nrow(d)==8640,all(table(d$id,d$n)==120),!anyDuplicated(d[,1:4]),
          all(is.na(d$RMG)==(d$n==10000)))
gm <- function(x)exp(mean(log(x)))
cells <- split(d,list(d$id,d$n),drop=TRUE)
tab <- do.call(rbind,lapply(cells,function(z){
  do.call(rbind,lapply(c("Reg","Wand","BR","K11","Matched","NoEdge","RMG"),function(comp){
    y <- z[[comp]]
    if(all(is.na(y)))return(NULL)
    x <- z$Fancy
    stopifnot(all(is.finite(x+y)))
    data.frame(z[1,1:3],comp=comp,Fancy=mean(x),other=mean(y),ratio=mean(x)/mean(y),
      gap=mean(x-y),se=sd(x-y)/sqrt(length(x)),logse=sd(x/mean(x)-y/mean(y))/sqrt(length(x)),
      med_ratio=median(x)/median(y),max_share=max(y)/sum(y),irregular=mean(z$irregular),
      outside=mean(z$outside))
  }))
}))
write.csv(tab,paste0(path,"pairs.csv"),row.names=FALSE)
summ <- function(z){
  se <- sqrt(sum(z$logse^2))/nrow(z)
  v <- gm(z$ratio)
  data.frame(s=z$s[1],comp=z$comp[1],cells=nrow(z),ratio=v,lo=v*exp(-1.96*se),hi=v*exp(1.96*se),
    wins=sum(z$ratio<1),clear=sum(z$gap< -2*z$se),loss=sum(z$gap>2*z$se),
    worst=max(z$ratio),median=median(z$ratio),gm_medians=gm(z$med_ratio),influential=sum(z$max_share>.25))
}
grouped <- function(t)do.call(rbind,lapply(split(t,list(t$s,t$comp),drop=TRUE),summ))
report <- rbind(grouped(tab),grouped(transform(tab,s="all")))
write.csv(report,paste0(path,"summary.csv"),row.names=FALSE)
print(report,digits=3,row.names=FALSE)
print(subset(tab,comp=="RMG" & (max_share>.25 | ratio>1)),digits=3,row.names=FALSE)
print(aggregate(irregular~s,subset(tab,comp=="RMG"),mean))
print(subset(tab, id %in% c("Separated","Lognormal","Spike") & comp=="Wand")[,1:9],digits=3,row.names=FALSE)
