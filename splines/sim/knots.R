source("sim/methods.R")
source("sim/balanced.R")
source(file.path(Sys.getenv("RESEARCH_DIR","../../../research"),"nonparametrics/semigroup-kde/code/r-package/R/jones_henderson.R"))
runs <- read.csv("sim/jh/runs.csv")
ids <- unique(runs$id)
labels <- c("Beta(4,4)","Two peaks","Quadratic","U-shaped","Truncated beta","Exponential","Broad peak","Decreasing beta","Half-normal","Local bump","Asymmetric mixture","Three peaks")
ink <- "#152F48"; teal <- "#00796D"; rust <- "#B54822"
for(n0 in unique(runs$n)){
  png(sprintf("sim/jh/knots-%d.png",n0),width=1680,height=1650,res=144)
  par(mfrow=c(4,3),mar=c(1.4,1.3,2,1.3),oma=c(1,1,6,1),xaxs="i",yaxs="i",family="sans",cex=1)
  for(i in seq_along(ids)){
    k <- ids[i]
    a <- subset(runs,n==n0 & id==k)
    set.seed(572913+100000*k+n0)
    u <- grid(4096)
    f <- jh_density(k,u)
    g <- c(0,cumsum((head(f,-1)+tail(f,-1))/8192))
    fits <- lapply(1:200,function(j) balanced_hist(jh_sample(k,n0),TRUE))
    err <- sapply(fits,function(b) sum(b$y^2*diff(b$t)-2*b$y*diff(approx(u,g,b$t)$y)))
    stopifnot(diff(range(err-a$Ours))<1e-4)
    b <- fits[[1]]
    delta <- 100*(mean(a$Ours)/mean(a$Regular)-1)
    plot.new();plot.window(c(0,1),c(-.85,1.12))
    mtext(sprintf("JH %02d   %s",k,labels[i]),3,adj=0,font=2,cex=.88,col=ink,line=.4)
    mtext(sprintf("%+.1f%%",delta),3,adj=1,font=2,cex=.9,col=if(delta<0)teal else rust,line=.4)
    scale <- max(f,b$y)
    rect(head(b$t,-1),0,tail(b$t,-1),b$y/scale,col="#D5EFEB",border=teal,lwd=1)
    lines(u,f/scale,col=ink,lwd=2.6)
    for(j in 1:6){
      t <- if(j==6) grid(length(b$y)) else fits[[j]]$t
      segments(t,-.12*j,t,-.12*j+.084,col=if(j==6)"#808A98" else teal,lwd=1.7)
    }
    axis(1,at=seq(0,1,.25),labels=c("0",".25",".50",".75","1"),tick=FALSE,mgp=c(1,0,0),cex.axis=.65,col.axis=ink)
    if(k %in% c(3,11,12,13))cat(n0,k,"first bins",length(b$y),"first knots",round(head(b$t,6),4),"last",round(tail(b$t,4),4),"median bins",median(sapply(fits,function(z)length(z$y))),"\n")
  }
  mtext(sprintf("Where the histogram puts its knots    /    n = %s",format(n0,big.mark=",")),3,outer=TRUE,adj=0,font=2,cex=1.45,line=4,col=ink)
  mtext("Navy curve = truth. Green histogram = first draw. Five green rows show boundaries on draws 1-5. Gray row = equal spacing for draw 1.",3,outer=TRUE,adj=0,line=2.35,col=ink,cex=.92)
  mtext("Percentages show the change in mean ISE against equal spacing at the same bin count over 200 draws. Negative favors adaptive placement.",3,outer=TRUE,adj=0,line=1,col=ink,cex=.9)
  dev.off()
}
