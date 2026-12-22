source("sim/jh_laws.R")
source("sim/oracle.R")
d <- read.csv("sim/jh/gain_runs.csv")
stopifnot(nrow(d)==19200)
gm <- function(x)exp(mean(log(x)))
rows <- cmp <- list()
for(k in ids){
 law <- law_jh(k)
 calc <- function(M){
  u <- (seq_len(M)-.5)/M; x <- sin(pi*u/2)^2; w <- pi/2*sin(pi*u)
  q <- oracle(k,x)
  f <- law$pdf(x)
  A <- mean(w*q); B <- mean(w*f*q^3)^(1/3); H <- mean(w*f*q)
  c(A=A,B=B,eff=H/B,matchedEff=1.5*H/(A+B^3/(2*A^2)))
 }
 o <- calc(196608)
 stopifnot(max(abs(o-calc(98304)))<.0001)
 m <- 1:512
 proj <- vapply(m,function(j)j*sum(diff(law$cdf(grid(j)))^2),0)
 for(n in unique(d$n)){
  z <- d[d$id==k & d$n==n,]
  stopifnot(nrow(z)==200)
  risk <- law$norm2-proj+(m-proj)/n
  stopifnot((513-law$norm2)/n>min(risk))
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,t(o),opt=min(risk),optbins=which.min(risk),t(colMeans(z[,-(1:3)])))
  for(u in c("Reg","C1"))for(v in setdiff(c("Reg","C1","Matched","BR","Dense","HistCV","K11","Wand","Spline","KDE"),u)){
    gap <- z[[v]]-z[[u]]
    cmp[[length(cmp)+1]] <- data.frame(id=k,n=n,u=u,v=v,ratio=mean(z[[u]])/mean(z[[v]]),gap=mean(gap),se=sd(gap)/sqrt(nrow(z)))
  }
 }
}
a <- do.call(rbind,rows); b <- do.call(rbind,cmp)
write.csv(a,"sim/jh/gain_summary.csv",row.names=FALSE)
write.csv(b,"sim/jh/gain_pairs.csv",row.names=FALSE)
show <- function(z)print(round(do.call(rbind,lapply(split(z,list(z$u,z$v),drop=TRUE),function(s)c(wins=sum(s$gap>0),plus=sum(s$gap>2*s$se),minus=sum(s$gap< -2*s$se),ratio=gm(s$ratio)))),3))
show(b)
tab <- function(z)c(theory=1-gm(z$eff),actual=1-gm(z$C1/z$Reg),place=1-gm(z$C1/z$Matched),count=1-gm(z$Matched/z$Reg),fixed=1-gm(z$C1/z$opt),excess=gm(z$Reg/z$opt)-1,BR=gm(z$Reg/z$BR),Wand=gm(z$Reg/z$Wand))
summ <- function(z,g)round(100*do.call(rbind,lapply(split(z,g),tab)),1)
print(summ(a,a$n));print(summ(a,a$id)); print(tab(a))
print(summ(subset(a,n==10000),ids))
png("sim/jh/gain.png",width=1680,height=870,res=140)
par(mfrow=c(1,2),mar=c(4.4,4.3,3,1),oma=c(1,0,2,1),family="sans",fg="#21384c",col.axis="#21384c",col.lab="#21384c",las=1)
teal <- "#007968"; blue <- "#4059ac"; gold <- "#ad5422"
plot(1:8,rep(0,8),ylim=c(-10,27),xaxt="n",xlab="Sample size",ylab="",type="n",main="Gain from irregular bins (%)")
axis(1,1:8,c("50","100","200","500","1k","2k","5k","10k"),cex.axis=.85)
abline(h=0,col="grey60")
for(j in 1:2){
 v <- c("Reg","Matched")[j]; col <- c(teal,blue)[j]
 lim <- 100*(1-gm(a[[c("eff","matchedEff")[j]]]))
 abline(h=lim,col=col,lty=2)
 text(1,lim+1.6,sprintf("Oracle %.1f%%",lim),adj=0,col=col,cex=.85)
 y <- 100*(1-tapply(a$C1/a[[v]],a$n,gm))
 lines(1:8,y,type="o",pch=c(16,17)[j],lwd=2,col=col)
}
legend("bottomright",c("vs regular plug-in","vs same bin count"),col=c(teal,blue),pch=16:17,bty="n",cex=.85)
z <- subset(a,n==10000)
x <- 100*(1-z$eff); y <- 100*(1-z$C1/z$opt)
plot(x,y,type="n",xlim=c(-3,44),ylim=c(-11,41),xlab="Predicted asymptotic gain (%)",ylab="",main="Gain vs best fixed grid at n = 10,000 (%)")
abline(h=0,col="grey65");abline(0,1,lty=2,col="grey45")
points(x,y,pch=16,col=ifelse(y>0,teal,gold),cex=1.1)
text(x,y,z$id,pos=c(4,2,4,4,2,2,4,4,4,4,4,4),cex=.82,offset=.5)
legend("topleft","Predicted = observed",lty=2,col="grey45",bty="n",cex=.85)
mtext("Jones-Henderson densities    /    200 paired draws per setting",outer=TRUE,side=3,font=2)
mtext("Positive gains favor the irregular rule. Left panel uses geometric mean risk ratios. Right panel labels identify densities.",side=1,outer=TRUE,cex=.8)
dev.off()
