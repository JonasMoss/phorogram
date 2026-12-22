# From the project root, run Rscript sim/bd/comb.R path/to/whole_paths.dll
source("../splines/sim/audit_lib.R")
source("sim/whole/hist.R")
source("sim/bd/laws.R")
args <- commandArgs(TRUE)
if(length(args)) dyn.load(args[1])
law <- bd_law(24)
z <- subset(read.csv("sim/bd/runs.csv"),id==24)
fit <- function(row){
  set.seed(row$seed)
  x <- law$draw(row$n)
  g <- line_grid(x)
  F <- law$cdf(g$t)
  path <- function(q){
    ix <- line_path(g,q)
    breaks <- g$t[ix]
    height <- diff(g$N[ix])/g$n/diff(breaks)
    list(x=breaks,y=c(height,tail(height,1)))
  }
  oracle <- path(F)
  # Loss difference on a half-line. The squared truth and tails cancel.
  contrast <- function(obj,cut){
    u <- pmax(cut,obj$x)
    v <- head(obj$y,-1)
    sum(v*(v*diff(u)-2*diff(law$cdf(u))))
  }
  scores <- function(obj) vapply(c(-Inf,2.7,2.89),function(cut)contrast(obj,cut),0)
  base <- scores(oracle)
  pilot <- function(mult){
    b <- mult*row$bw
    q <- line_mass(x,g,b)
    obj <- path(q)
    excess <- scores(obj)-base
    list(hist=obj,b=b,mid=head(g$t,-1)+g$step/2,d=diff(q)/g$step,
         loss=row$oracle+excess[1],right=excess[2],last=excess[3])
  }
  full <- pilot(1)
  half <- pilot(.5)
  stopifnot(abs(full$loss-row$SJ)<1e-10)
  flat <- function(h) !any(abs(h$x-62/21)<1/63)
  list(full=full,half=half,oracle=oracle,
       stats=data.frame(n=row$n,rep=row$rep,bw=row$bw,oracle=row$oracle,
          SJ=row$SJ,half=half$loss,right=full$right,last=full$last,
          flat=flat(full$hist),half_flat=flat(half$hist),oracle_flat=flat(oracle)))
}
stats <- do.call(rbind,lapply(seq_len(nrow(z)),function(i)fit(z[i,])$stats))
write.csv(stats,"sim/bd/comb.csv",row.names=FALSE)
print(sapply(split(stats,stats$n),function(a) with(a,c(
    median_bw=median(bw),ratio=mean(SJ)/mean(oracle),half_ratio=mean(half)/mean(oracle),
    right_share=sum(right)/sum(SJ-oracle),last_share=sum(last)/sum(SJ-oracle),
    reduction=1-mean(half)/mean(SJ),mean_gain=mean(SJ-half),se=sd(SJ-half)/sqrt(nrow(a)),
    wins=sum(half<SJ),flat=sum(flat),half_flat=sum(half_flat),oracle_flat=sum(oracle_flat)))))

# Choose the sample by its original SJ projection loss alone.
draw_comb <- function(n0){
  a <- subset(z,n==n0)
  row <- a[which.min(abs(a$SJ-median(a$SJ))),]
  obj <- fit(row)
  ink <- "#182C42"; cols <- c(ink,"#B54620","#1767AD","#008066")
  png(sprintf("sim/bd/comb-%d.png",n0),width=1800,height=1120,res=160,
      bg="white",type="cairo")
  on.exit(dev.off())
  layout(matrix(c(1,1,2,3),2,byrow=TRUE),heights=c(1,1.08))
  par(oma=c(0,0.6,5.2,1),mar=c(2.4,3,2.3,.7),family="sans",las=1,
      mgp=c(1.9,.45,0),tcl=-.24,col.axis="#455669",cex.axis=.87)
  panel <- function(p,limits,title,zoom=FALSE){
    plot(NA,xlim=limits,ylim=c(0,if(n0==256).72 else .5),axes=FALSE,
         xlab="",ylab="",xaxs="i",yaxs="i")
    if(!zoom) rect(2.7,0,3.04,.72,col="#EBF1F7",border=NA)
    abline(h=seq(0,.7,.1),col="#DFE5EB",lwd=.8)
    axis(1,if(zoom)seq(2.7,3,.05) else -3:3,col="#9EADBD")
    axis(2,at=seq(0,.7,.1),col=NA,col.ticks=NA)
    mtext(title,side=3,line=.55,adj=0,col=ink,font=2,cex=.9)
    lines(obj$oracle,type="s",col=cols[4],lwd=1.8)
    lines(p$hist,type="s",col=cols[3],lwd=2)
    lines(p$mid,p$d,col=cols[2],lwd=2.6)
    s <- seq(limits[1],limits[2],length.out=3000)
    lines(s,law$d(s),col=ink,lty=2,lwd=1.9)
  }
  panel(obj$full,c(-3.35,3.23),"Full density with the SJ bandwidth")
  mtext(sprintf("Smooth comb    /    n = %s",format(n0,big.mark=",")),outer=TRUE,
        line=3.38,adj=.04,font=2,col=ink,cex=1.32)
  mtext(sprintf("Replicate %d of 100, closest to the median SJ histogram error",row$rep),
        outer=TRUE,line=2.02,adj=.041,col="#455669",cex=.87)
  legend("topleft",inset=c(0,-.32),xpd=NA,horiz=TRUE,col=cols,
         legend=c("True density","KDE pilot","Honest histogram","Grid oracle"),
         lwd=c(1.9,2.6,2,1.8),lty=c(2,1,1,1),bty="n",cex=.97,text.col=ink)
  panel(obj$full,c(2.7,3.04),sprintf("SJ bandwidth   h = %.4f",obj$full$b),TRUE)
  panel(obj$half,c(2.7,3.04),sprintf("Half bandwidth   h = %.4f",obj$half$b),TRUE)
}
for(n0 in sort(unique(z$n))) draw_comb(n0)
