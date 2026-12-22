o <- read.csv("sim/jh/default_sizes.csv")
s <- read.csv("sim/jh/default_summary.csv")
v <- subset(s,method=="Dense")
a <- 100*(xtabs(mise~id+n,subset(s,method=="C1"))/xtabs(mise~id+n,v)-1)
ink <- "#182E47"
png("sim/jh/default.png",1440,970,res=145)
par(mar=c(1,1,1,1),xaxs="i",yaxs="i",family="sans")
plot.new();plot.window(c(-2.65,8.65),c(-1.6,15.5))
text(-2.6,15,"Adaptive histogram vs Birge-Rozenholc",adj=0,font=2,col=ink,cex=1.55)
text(-2.6,14.2,"Change in mean ISE (%) compared with BR over 1 to 128 bins. Negative values favor the adaptive grid.",adj=0,col=ink,cex=.91)
text(1:8,13.15,format(as.numeric(colnames(a)),big.mark=",",trim=TRUE),col=ink,font=2)
lab <- c("Beta(4,4)","Two peaks","Quadratic","U-shaped","Truncated beta","Exponential","Broad peak","Decreasing beta","Half-normal","Local bump","Asymmetric mixture","Three peaks")
for(i in 1:12){
 y <- 13-i
 text(-2.6,y,sprintf("%02d   %s",as.integer(rownames(a)[i]),lab[i]),adj=0,col=ink,cex=.86)
 d <- a[i,]
 rect(1:8-.48,y-.46,1:8+.48,y+.46,col=ifelse(d< -20,"#00766C",ifelse(d<0,"#CFEEE6",ifelse(d<20,"#FFECDE","#BC502D"))),border=NA)
 text(1:8,y,sprintf("%+.1f",d),col=ifelse(d< -20|d>=20,"white",ink),cex=.82)
}
text(-2.6,-.15,"Median change (%)",adj=0,font=2,col=ink)
text(1:8,-.15,sprintf("%+.1f",apply(a,2,median)),font=2,col=ink)
text(-2.6,-1.08,"200 paired samples per cell. Dark shading indicates a change of at least 20% in magnitude.",adj=0,col=ink,cex=.8)
dev.off()
