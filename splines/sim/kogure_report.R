source("sim/jh_laws.R")
d <- read.csv("sim/jh/kogure_runs.csv")
stopifnot(nrow(d)==19200)
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in unique(d$n)){
  z <- d[d$id==k & d$n==n,]
  set.seed(309827+100000*k+n)
  chk <- vapply(z$bins,function(m) hist_ise(hist_fit(law$draw(n),grid(m)),law),0)
  stopifnot(all(abs(chk-z$Matched)<1e-9))
  for(method in grep("^K[12]",names(z),value=TRUE)){
   y <- z[[method]]
   gap <- y-z$C1
   rows[[length(rows)+1]] <- data.frame(id=k,n=n,method=method,C1=mean(z$C1),K=mean(y),ratio=mean(z$C1)/mean(y),gap=mean(gap),se=sd(gap)/sqrt(length(y)),bins=mean(z$bins),kbins=mean(z[[paste0("bins",method)]]),BR=mean(z$BR))
  }
 }
}
a <- do.call(rbind,rows)
write.csv(a,"sim/jh/kogure_summary.csv",row.names=FALSE)
tab <- function(z)c(win=sum(z$gap>0),strong=sum(z$gap>2*z$se),loss2=sum(z$gap< -2*z$se),geo=exp(mean(log(z$ratio))),median=median(z$ratio),bins=mean(z$bins),kbins=mean(z$kbins),KbeatsBR=sum(z$K<z$BR))
showtab <- function(z,g) print(round(do.call(rbind,lapply(split(z,g),tab)),3))
showtab(a,a$method)
for(m in c("K11","K13","K23")){
 z <- subset(a,method==m)
 print(m)
 showtab(z,z$n)
 print(round(tapply(z$ratio,z$id,median),2))
}
print(subset(a,method=="K11" & ratio>=1))
# Show relative MISE on a symmetric log scale, with actual ratios printed.
png("sim/jh/kogure.png",width=1500,height=925,res=145)
par(mfrow=c(1,2),mar=c(3,3,3,1),oma=c(2,1,3,1),family="sans")
for(m in c("K11","K23")){
 z <- subset(a,method==m)
 plot.new()
 plot.window(c(.5,8.5),c(.5,12.5),xaxs="i",yaxs="i")
 pal <- colorRampPalette(c("#006459","#b2dfd4","#faf8f4","#f6c395","#a53018"))(201)
 for(i in seq_len(nrow(z))){
   x <- match(z$n[i],sort(unique(z$n)))
   y <- 13-match(z$id[i],ids)
   r <- z$ratio[i]
   v <- max(-1,min(1,log2(r)))
   rect(x-.5,y-.5,x+.5,y+.5,col=pal[101+round(100*v)],border="white")
   text(x,y,sprintf("%.2f",r),cex=.76,col=if(abs(v)>.74)"white" else "#122735")
 }
 axis(1,1:8,c("50","100","200","500","1k","2k","5k","10k"),tick=FALSE,cex.axis=.75,line=-.6)
 axis(2,12:1,ids,tick=FALSE,las=1,line=-.55,cex.axis=.8)
 title(if(m=="K11")"Unit multipliers" else "Double width, triple cap",cex.main=.96)
 mtext("Sample size",1,1.55,cex=.77)
}
mtext("Mean ISE ratio    /    C = 1   divided by   Kogure Rule 5",3,outer=TRUE,line=1,font=2)
mtext("Rows are Jones-Henderson targets.   Green below 1 favors our histogram.   Orange above 1 favors Kogure.",1,outer=TRUE,line=.4,cex=.78)
dev.off()
best <- do.call(rbind,lapply(split(a,list(a$id,a$n)),function(z) z[which.min(z$K),]))
print(c(wins=sum(best$ratio<1),large=sum(best$ratio<1 & best$n>=500),geo=exp(mean(log(best$ratio)))))
