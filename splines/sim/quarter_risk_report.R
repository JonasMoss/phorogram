folder <- "sim/quarter"
d <- read.csv(file.path(folder,"risk_runs.csv"))
stopifnot(nrow(d)==14040,!anyDuplicated(d[,1:5]))
gm <- function(x)exp(mean(log(x)))
tab <- do.call(rbind,lapply(split(d,list(d$group,d$id,d$n),drop=TRUE),function(z){
  diff <- z$Risk-z$Binom
  data.frame(z[1,1:4],reps=nrow(z),t(colMeans(z[,-(1:5)])),
             ratio=mean(z$Risk)/mean(z$Binom),finite_ratio=mean(z$Finite)/mean(z$Binom),
             global_ratio=mean(z$RiskGlobal)/mean(z$BinomGlobal),
             gap=mean(diff),se=sd(diff)/sqrt(nrow(z)),
             logse=sd(z$Risk/mean(z$Risk)-z$Binom/mean(z$Binom))/sqrt(nrow(z)))
}))
stopifnot(nrow(tab)==99)
write.csv(tab,file.path(folder,"risk_pairs.csv"),row.names=FALSE)
summary_row <- function(label,z){
  lr <- sqrt(sum(z$logse^2))/nrow(z)
  v <- gm(z$ratio)
  data.frame(label=label,cells=nrow(z),ratio=v,low=v*exp(-1.96*lr),high=v*exp(1.96*lr),
     finite=gm(z$finite_ratio),global=gm(z$global_ratio),wins=sum(z$gap<0),
     plus=sum(z$gap< -2*z$se),minus=sum(z$gap>2*z$se),best=min(z$ratio),worst=max(z$ratio),
     oldFrac=mean(z$oldFrac),newFrac=mean(z$newFrac),oldTop=mean(z$oldTop),newTop=mean(z$newTop))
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
write.csv(report,file.path(folder,"risk_summary.csv"),row.names=FALSE)
print(report,digits=3,row.names=FALSE)
print(byvar(a,a$id)[,c("label","ratio","wins","best","worst")],digits=3,row.names=FALSE)
print(w[,c("id","Binom","Risk","ratio","finite_ratio","oldFrac","newFrac","oldBins","newBins","oldHits","newHits","gap","se")],digits=3,row.names=FALSE)
print(subset(a,n==2000 | ratio<1)[,c("id","n","Binom","Risk","ratio","oldFrac","newFrac","gap","se")],digits=3,row.names=FALSE)
# Under f=1 the conditional number of middle observations given T is
# Bin(T,1/2). Sum marginal flag probabilities, without assuming independence.
n <- 3125
m <- 0:n
# D = 2*middle - m. Extreme negative values giving 4 D^2 > 11 m.
cut <- ceiling((m-sqrt(11*m/4))/2)-1
tailprob <- 2*pbinom(cut,m,.5)
q <- sapply(c(40,80,160),function(b)sum(dbinom(m,n,4/b)*tailprob))
cat("Exact uniform flag probabilities by scale",q,"expected total",sum(q*(c(40,80,160)-3)),"\n")
