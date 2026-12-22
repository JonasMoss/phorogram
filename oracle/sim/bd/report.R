small <- "--small" %in% commandArgs(TRUE)
sizes <- if(small)c(20,50,100,250,1000) else c(256,4096,65536)
reps <- if(small)1000 else 100
out <- function(file)paste0("sim/bd/",if(small)"small-" else "",file)
d <- read.csv(out("runs.csv"))
stopifnot(nrow(d)==10*length(sizes)*reps,!anyDuplicated(d$seed),
  setequal(d$n,sizes),all(table(d$id,d$n)==reps))
print(colSums(is.na(d)))
print(aggregate(wand_warn~id+n,d,sum))
ids <- c(4:7,10,11,21:24)
labels <- c("Laplace","Logistic","Cauchy","Gumbel","Symmetric Pareto",
 "Normal","Marronite","Skewed bimodal","Claw","Smooth comb")
methods <- c("SJ","FD","Wand","BR","RMG","oracle")
res <- do.call(rbind,lapply(split(d,list(d$id,d$n)),function(g){
 do.call(rbind,lapply(methods,function(m){
  ok <- is.finite(g[[m]]) & is.finite(g$SJ)
  v <- g[[m]][ok]; y <- g$SJ[ok]; r <- mean(v)/mean(y)
  data.frame(id=g$id[1],label=labels[match(g$id[1],ids)],n=g$n[1],method=m,
    reps=sum(ok),MISE=mean(v),SE=sd(v)/sqrt(length(v)),ratio=r,
    ratio_SE=sd(v-r*y)/mean(y)/sqrt(length(v)),delta=mean(v-y),
    paired_SE=sd(v-y)/sqrt(length(v)))
 }))
}))
write.csv(res,out("summary.csv"),row.names=FALSE)
print(with(res,tapply(ratio,list(method,n),median)),digits=3)
print(subset(res,ratio<1 & method!="oracle"),digits=3)
print(with(subset(res,method=="oracle"),tapply(1/ratio,list(id,n),mean)),digits=3)
print(with(subset(res,method=="SJ"),tapply(MISE,list(id,n),mean)),digits=4)
stopifnot(all(res$reps==reps))
tab <- with(res,tapply(ratio,list(method,n),median))
bs <- intToUtf8(92)
rows <- vapply(colnames(tab),function(key){
 vals <- c(median(1/subset(res,method=="oracle" & res$n==as.numeric(key))$ratio),
           tab[c("FD","Wand","BR","RMG"),key])
 paste0(paste(c(key,sprintf("%.2f",vals)),collapse=" & ")," ",bs,bs)
},"")
writeLines(c(rows,paste0(bs,"bottomrule")),if(small)"note/small-table.tex" else "note/table.tex")
# Inspect the density-specific results behind the medians.
mat <- with(res,tapply(MISE,list(id,n,method),mean))
J <- length(sizes)
step <- if(small)1.06 else 1.33
panel <- step*J
width <- 11+2*(panel-3.99)
png(out("relative.png"),width=round(width*140),height=1010,res=155)
par(mar=c(0,0,0,0),xaxs="i",yaxs="i",family="sans")
plot.new();plot.window(c(0,width),c(0,14))
ink <- "#182e42"
txt <- function(x,y,s,...)text(x,y,s,col=ink,...)
txt(.22,13.35,"Projected histogram risk across ten whole-line densities",adj=0,font=2,cex=1.35)
txt(.22,12.66,sprintf("Mean integrated squared error ratios   /   %s paired samples per setting   /   smaller is better",format(reps,big.mark=",")),adj=0,cex=.88)
y <- 10.23-(0:9)*.965
txt(.23,11.08,"Density",adj=0,font=2)
txt(.23,y,labels,adj=0,cex=.94)
for(i in 1:2){
 center <- 2.545+panel/2+(i-1)*(panel+.23)
 txt(center,11.96,c("Projection / grid oracle","Projection / best competitor")[i],font=2,cex=.94)
 segments(center-panel/2+.025,11.6,center+panel/2-.025,11.6,col=ink)
 for(j in seq_len(J)){
  x <- center+(j-(J+1)/2)*step
  txt(x,11.08,format(sizes[j],big.mark=","),font=2,cex=.9)
  r <- mat[,j,"SJ"]/if(i==1) mat[,j,"oracle"] else
          apply(mat[,j,c("BR","FD","Wand","RMG")],1,min)
  palette <- colorRampPalette(c("#75c5bb","#edf4f1","#ffb580","#f58b66"))(151)
  col <- palette[round(pmin(150,pmax(0,50+log2(r)*30)))+1]
  rect(x-step/2+.035,y-.445,x+step/2-.035,y+.445,border=NA,col=col)
  txt(x,y,sprintf("%.2f",r),cex=.92)
 }
}
txt(.22,.67,"Right panel     Below 1 favors the projection. The comparator is chosen separately for each density and sample size.",adj=0,cex=.8)
txt(.22,.27,"The grid oracle shares the projection's fixed exterior bins. Wand issued grid warnings for heavy-tailed samples.",adj=0,cex=.8)
dev.off()
