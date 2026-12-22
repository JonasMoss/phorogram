source("sim/methods.R")
out <- "sim/results"
s <- read.csv(file.path(out,"summary.csv"))
dat <- read.csv(file.path(out,"sensitivity.csv"))
ink <- "#182C40"; muted <- "#4E6478"; teal <- "#007F75"; coral <- "#CA572C"
openplot <- function(file,w,h) {
  png(file.path(out,file),width=w,height=h,res=130,bg="#FFFFFF")
  par(family="sans",fg=ink,col=ink,col.axis=muted,mai=rep(0,4),xaxs="i",yaxs="i")
}
openplot("sensitivity.png",1320,650)
par(mfrow=c(1,3),oma=c(4,4,6,1),mar=c(2,1.6,2,1))
for (name in c("Twins","Spike","Skew")) {
  z <- subset(dat,target==name & k>=6)
  plot(z$k,1000*z$ise,type="n",axes=FALSE,ann=FALSE,xlim=c(5.7,18.3),ylim=c(0,45))
  for (v in seq(0,40,10)) abline(h=v,col="#DEE7EB")
  axis(1,at=seq(6,18,2),tck=0,col=NA,mgp=c(1,.5,0))
  if(name=="Twins") axis(2,at=seq(0,40,10),las=1,tck=0,col=NA,mgp=c(1,.4,0))
  lines(z$k,1000*z$ise,type="o",pch=16,col=coral,lwd=2.2)
  lines(z$k,1000*z$pooled,type="o",pch=16,col=teal,lwd=2.2)
  mtext(switch(name,Twins="Twin peaks",Spike="Narrow spike",Skew="Skewed beta"),3,font=2,line=.5,adj=0,cex=1)
}
mtext("Where pilot resolution matters",3,outer=TRUE,line=3.4,adj=0,cex=1.45,font=2)
mtext("MISE x 1,000   /   16,384 observations   /   100 paired simulations per point",3,outer=TRUE,line=1.75,adj=0,cex=.94,col=muted)
mtext("Forward difference",3,outer=TRUE,line=.25,adj=0,col=coral,font=2,cex=.9)
mtext("Pooled squared differences",3,outer=TRUE,line=.25,adj=.33,col=teal,font=2,cex=.9)
mtext("Number of pilot bins",1,outer=TRUE,line=1.25,cex=.95)
dev.off()

methods <- c("Theorem","Practical","Pooled","Matched","BR","HistCV","Spline","KDEcv")
labs <- c("Theorem","Practical","Pooled","Matched","BR","Hist CV","Spline CV","KDE CV")
targets <- names(laws)
for(n0 in unique(s$n)) {
  z <- as.matrix(xtabs(mise~target+method,subset(s,n==n0)))[targets,methods]
  openplot(paste0("risk-",n0,".png"),1480,610)
  plot.new(); plot.window(xlim=c(0,10.1),ylim=c(2.5,13.5))
  text(.28,12.82,"Smooth densities on [0, 1]",font=2,cex=1.65,adj=0)
  text(.28,12.05,sprintf("MISE x 1,000    /    n = %s    /    %d repetitions    /    lower is better",
    format(n0,big.mark=","),as.integer(strsplit(readLines(file.path(out,"settings.txt"))[2]," ")[[1]][2])),adj=0,col=muted)
  xx <- 2.16+0:7*1.01
  text(xx,11.05,labs,font=2,cex=.88)
  for(i in seq_along(targets)) {
    y <- 11-i
    text(.28,y,c("Uniform","Linear","Quadratic","Skewed beta","Twin peaks","Narrow spike",
      "RMG 13","RMG 14","RMG 15","RMG 16")[i],adj=0,font=2,cex=.91)
    ratio <- z[i,]/min(z[i,])
    rect(xx-.49,y-.45,xx+.49,y+.45,col=ifelse(ratio==1,teal,
      ifelse(ratio<1.25,"#D5EFE7",ifelse(ratio>4,"#FBEADF","#F0F4F7"))),border=NA)
    text(xx,y,formatC(1000*z[i,],digits=2,format="f"),cex=.89,
      col=ifelse(ratio==1,"white",ink))
  }
  text(.28,3.95,"Dark green = lowest estimate in row      Light green = within 25%      Peach = over 4x the lowest",adj=0,cex=.9,col=muted)
  text(.28,3.25,"Matched uses the practical pilot's sample and bin count on a regular grid.",adj=0,cex=.85,col=muted)
  dev.off()
}

# One prespecified example, independent of the main Monte Carlo draws.
set.seed(837)
x <- laws$Twins$draw(16384)
z <- select_models(x)
fits <- list(pilot(x),pilot(x,TRUE),pilot(x,TRUE,pooled=TRUE),z$spline)
titles <- c("Theorem pilot","Practical pilot","Pooled slopes","Linear spline CV")
openplot("example.png",1320,880)
par(mfrow=c(2,2),oma=c(2,3,5,1),mar=c(2,2,3,1))
for(i in seq_along(fits)) {
  fit <- fits[[i]]
  plot(NA,xlim=c(0,1),ylim=c(-.28,3.15),ann=FALSE,axes=FALSE)
  abline(h=0:3,col="#E3E9EC")
  axis(1,at=seq(0,1,.2),col=NA,tck=0,mgp=c(1,.3,0))
  axis(2,at=0:3,las=1,col=NA,tck=0,mgp=c(1,.3,0))
  col <- c("#81679F",coral,teal,"#2164AC")[i]
  if(i<4) {
    lines(fit$t,c(fit$y,tail(fit$y,1)),type="s",col=col,lwd=2.4)
    segments(fit$t,-.21,fit$t,-.045,col=col,lwd=1.3)
  } else lines(fit$t,fit$y,col=col,lwd=2.4)
  curve(laws$Twins$pdf(x),add=TRUE,col=ink,lty=2,lwd=2)
  sub <- if(i<4) sprintf("%d pilot bins, %d final bins",fit$k,length(fit$y)) else sprintf("%d intervals",z$spline_m)
  mtext(titles[i],3,line=1.35,adj=0,font=2,cex=1.08,col=col)
  mtext(sub,3,line=.15,adj=0,cex=.86,col=muted)
}
mtext("How the pilot places bins around two peaks",3,outer=TRUE,line=2.6,adj=0,cex=1.45,font=2)
mtext("Same 16,384 draws in each panel. Dashed curves show the truth. Ticks mark histogram boundaries.",3,outer=TRUE,line=1,adj=0,cex=.93,col=muted)
dev.off()
