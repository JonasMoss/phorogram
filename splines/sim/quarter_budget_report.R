folder <- "sim/quarter"
d <- read.csv(file.path(folder,"budget_runs.csv"))
stopifnot(nrow(d)==14040,!anyDuplicated(d[,1:5]))
gm <- function(x)exp(mean(log(x)))
tab <- do.call(rbind,lapply(split(d,list(d$group,d$id,d$n),drop=TRUE),function(z){
  diff <- z$Budget-z$Binom
  data.frame(z[1,1:4],reps=nrow(z),t(colMeans(z[,-(1:5)])),
    ratio=mean(z$Budget)/mean(z$Binom),vsRisk=mean(z$Budget)/mean(z$Risk),
    gap=mean(diff),se=sd(diff)/sqrt(nrow(z)),
    logse=sd(z$Budget/mean(z$Budget)-z$Binom/mean(z$Binom))/sqrt(nrow(z)))
}))
stopifnot(nrow(tab)==99)
write.csv(tab,file.path(folder,"budget_pairs.csv"),row.names=FALSE)
summary_row <- function(label,z){
  lr <- sqrt(sum(z$logse^2))/nrow(z)
  v <- gm(z$ratio)
  data.frame(label=label,cells=nrow(z),ratio=v,low=v*exp(-1.96*lr),high=v*exp(1.96*lr),
     vsRisk=gm(z$vsRisk),wins=sum(z$ratio<1-1e-10),ties=sum(abs(z$ratio-1)<=1e-10),
     plus=sum(z$gap< -2*z$se),minus=sum(z$gap>2*z$se),best=min(z$ratio),worst=max(z$ratio),
     changed=mean(z$changed),oldFrac=mean(z$oldFrac),fraction=mean(z$fraction))
}
a <- subset(tab,group=="audit")
e <- subset(tab,group=="extra")
w <- subset(tab,group=="waves")
byvar <- function(z,g){
  x <- split(z,g)
  do.call(rbind,Map(summary_row,names(x),x))
}
report <- rbind(summary_row("audit",a),byvar(a,a$s),byvar(a,a$n),summary_row("extra",e),
    byvar(e,e$id),summary_row("waves excl uniform",subset(w,id!="cos0")))
write.csv(report,file.path(folder,"budget_summary.csv"),row.names=FALSE)
print(report,digits=5,row.names=FALSE)
print(w[,c("id","Binom","Budget","ratio","oldHits","hits","gap","se")],digits=4,row.names=FALSE)
print(subset(tab,abs(ratio-1)>.01 | abs(gap)>2*se)[,c("id","n","ratio","gap","se")],digits=3,row.names=FALSE)
