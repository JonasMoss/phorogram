# Run after bin-counts.R and cv.R from the project root, with the libraries of cv.R:
# Rscript sim/bd/bin-report.R PATHS_LIB CV_LIB. The pilot has the cross-validated bandwidth.
source("sim/bd/cv.R")
# pre_path from bin-counts.R, without the packages that the competitors need.
for(e in parse("sim/bd/bin-counts.R")) if(is.call(e) && identical(e[[2]],quote(pre_path))) eval(e)
for(lib in commandArgs(TRUE)) dyn.load(lib)
key <- c("id","n","rep","seed")
both <- merge(merge(read.csv("sim/bd/bin-counts.csv")[c(key,"pre_loss","pre","post","tail")],
  rbind(read.csv("sim/bd/small-runs.csv"),read.csv("sim/bd/runs.csv"))[c(key,"oracle")],by=key),
  read.csv(gzfile("sim/bd/cv-runs.csv.gz")),by=key)
stopifnot(nrow(both)==53000)
z <- subset(both,id==11 & n==250)
# Choose the sample jointly closest to the median loss ranks.
rk <- apply(z[c("pre_loss","oracle","CV")],2,rank)
row <- z[which.min(rowSums((rk-(nrow(z)+1)/2)^2)),]
print(row)
print(colMeans(z[c("pre_loss","oracle","CV")]))
set.seed(row$seed)
x <- rnorm(row$n)
g <- line_grid(x)
F <- pnorm(g$t)
ix <- list(pre_path(g$t,F,row$n),line_path(g,F),
           line_path(g,line_mass(x,g,cv_bw(x))))
stopifnot(nrow(g$tail)==0)
pdf("note/oracle-comparison.pdf",width=7.65,height=2.22,
    family="Helvetica",useDingbats=FALSE)
par(mfrow=c(1,3),mar=c(1.65,1.6,2.8,.2),mgp=c(1,.24,0),tcl=-.18,
    xaxs="i",yaxs="i",las=1,cex=1,fg="#374653",col.axis="#374653")
for(i in 1:3){
  j <- ix[[i]]
  t <- g$t[j]
  p <- diff(g$N[j])/row$n
  y <- p/diff(t)
  ise <- 1/(2*sqrt(pi))+sum(y*(p-2*diff(F[j])))
  stopifnot(abs(ise-c(row$pre_loss,row$oracle,row$CV)[i])<1e-10,
            sum(p>0)==c(row$pre,row$post,row$bins_cv)[i])
  plot.new()
  plot.window(c(-3.6,3.6),c(0,.52))
  abline(h=c(.2,.4),col="#DCE2E6",lwd=.8)
  rect(head(t,-1),0,tail(t,-1),y,col=c("#C3D7ED","#A6DAD2","#EED2A4")[i],
       border=c("#315D8A","#146359","#835521")[i],lwd=.85)
  curve(dnorm(x),add=TRUE,lwd=2,n=400,col="#1B1F23")
  axis(1,at=-3:3,cex.axis=.76,col="#637280")
  axis(2,at=c(0,.2,.4),labels=c("0",".2",".4"),cex.axis=.76,col=NA,col.ticks=NA)
  mtext(c("Before sampling","After sampling","Kernel pilot")[i],
        side=3,line=1.35,font=2,cex=.96)
  mtext(sprintf("%d bars    ISE %.4f",sum(p>0),ise),side=3,line=.15,cex=.83,
        col="#374653")
}
invisible(dev.off())
stat <- c(pre="pre",post="post",pilot="bins_cv",tail="tail")
s <- do.call(rbind,lapply(split(both,list(both$id,both$n)),function(d){
  v <- as.matrix(d[stat]); colnames(v) <- names(stat)
  cbind(data.frame(id=d$id[1],n=d$n[1]),t(colMeans(v)),t(100*apply(v,2,sd)/sqrt(nrow(v))/colMeans(v)) |>
    `colnames<-`(paste0("se_pct_",names(stat))))
}))
sizes <- c(20,50,100,250,1000,4096,65536)
tab <- vapply(sizes,function(nn){
  a <- subset(s,n==nn & id==11)
  b <- subset(s,n==nn & id==6)
  v <- c(a$pre,a$post,a$pilot,b$pre,b$post,b$pilot,b$tail)
  paste0(paste(c(nn,sprintf("%.1f",v)),collapse=" & ")," \\\\")
},"")
writeLines(c(tab,"\\bottomrule"),"note/bin-table.tex")
print(tab)
print(subset(s,id==11,select=c(n,pre,post,pilot)) |>
      transform(before=pre/n^(1/3),after=post/n^(1/3),cv=pilot/n^(1/3)))
print(subset(s,id %in% c(6,11)),digits=3)
