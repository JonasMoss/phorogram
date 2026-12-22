source("sim/local_variants.R")
d <- read.csv("sim/jh/variant_runs.csv",check.names=FALSE)
stopifnot(nrow(d)==19200)
vs <- names(d)[8:ncol(d)]
refs <- c("C1","Reg","BR","K11")
a <- do.call(rbind,lapply(split(d,list(d$id,d$n)),function(z){
 stopifnot(nrow(z)==200)
 x <- as.matrix(z[,vs])
 do.call(rbind,lapply(refs,function(ref){
  y <- z[[ref]]
  g <- x-y
  data.frame(id=z$id[1],n=z$n[1],ref=ref,method=vs,ratio=colMeans(x)/mean(y),
             mise=colMeans(x),gap=colMeans(g),se=apply(g,2,sd)/sqrt(nrow(z)),row.names=NULL)
 }))
}))
gm <- function(x)exp(mean(log(x)))
s <- do.call(rbind,lapply(split(a,list(a$method,a$ref)),function(z){
 data.frame(method=z$method[1],ref=z$ref[1],wins=sum(z$gap<0),plus=sum(z$gap< -2*z$se),
 minus=sum(z$gap>2*z$se),geo=gm(z$ratio),med=median(z$ratio),worst=max(z$ratio),
 over2=sum(z$ratio>2),small=gm(z$ratio[z$n<=200]),large=gm(z$ratio[z$n>=500]))
}))
write.csv(a,"sim/jh/variant_pairs.csv",row.names=FALSE)
write.csv(s,"sim/jh/variant_summary.csv",row.names=FALSE)
z <- subset(s,ref=="C1")
z <- z[match(vs,z$method),]
for(v in c("geo","worst","wins")){
 m <- matrix(z[[v]],8,5,dimnames=list(families,multipliers))
 print(round(m,3))
}
best <- z$method[which.min(z$geo)]
safe <- z$method[which.min(z$worst)]
print(subset(s,method %in% c(best,safe)))
for(m in unique(c(best,safe))){
 u <- subset(a,method==m & ref=="C1")
 print(round(xtabs(ratio~id+n,u),2))
}
png("sim/jh/variants.png",width=1620,height=795,res=144)
par(mfrow=c(1,2),mar=c(3,6.5,3,1),oma=c(2,0,2,1),family="sans")
for(metric in c("geo","worst")){
 plot.new()
 plot.window(c(.5,5.5),c(.5,8.5),xaxs="i",yaxs="i")
 pal <- colorRampPalette(c("#15796c","#bce4d4","#f8f6ef","#f4c095","#b33b25"))(201)
 val <- matrix(z[[metric]],8,5)
 for(i in 1:8) for(j in 1:5){
  y <- 9-i
  h <- val[i,j]
  v <- if(metric=="geo") (h-1.12)/.11 else log2(h/4)/1.3
  rect(j-.5,y-.5,j+.5,y+.5,col=pal[round(101+100*max(-1,min(1,v)))],border="white")
  text(j,y,sprintf(if(metric=="geo")"%.3f" else "%.2f",h),col=if(abs(v)>.76)"white" else "#17283c",cex=.94)
 }
 axis(1,1:5,multipliers,tick=FALSE,line=-.6)
 axis(2,8:1,c("Counts","Two grids","Shifted","Blend","Moment","Corrected","Hybrid","All four"),las=1,tick=FALSE,line=-.55,cex.axis=.9)
 title(if(metric=="geo")"Geometric mean ratio" else "Worst ratio",cex.main=1)
 mtext("Pilot multiplier",1,1.55,cex=.84)
}
mtext("Local variants relative to the original irregular histogram",3,outer=TRUE,line=.5,font=2)
mtext("Lower is better. All ratios exceed 1. Colors compare settings within each panel.",1,outer=TRUE,line=.3,cex=.86)
dev.off()
print(subset(s,method=="Count_2"))
print(subset(a,method=="Blend_2" & ref=="C1" & n==10000 & id==14))
