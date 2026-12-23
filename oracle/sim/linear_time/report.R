# Rscript sim/linear_time/report.R [unit], from oracle/
base_dir <- "sim/linear_time"
raw_dir <- if("--archive" %in% commandArgs(TRUE)) file.path(base_dir,"runs") else "../.lake/spline-study"
paired <- function(a,b) {
  r <- mean(a)/mean(b)
  c(r,sd(a-r*b)/sqrt(length(a))/mean(b))
}

summarize <- function(d,domain,methods,pairs) {
  stopifnot(all(is.finite(as.matrix(d[c("base","wide","oracle")]))))
  a <- do.call(rbind,lapply(split(d,list(d$n,d$id),drop=TRUE),function(v){
    means <- colMeans(v[methods])
    ratios <- unlist(lapply(pairs,function(z) {
      nm <- paste(z,collapse="_vs_")
      setNames(paired(v[[z[1]]],v[[z[2]]]),c(nm,paste0(nm,"_se")))
    }))
    features <- c(extend=mean(v$j!=v$wide_j),bins=mean(v$bins),wide_bins=mean(v$wide_bins))
    data.frame(n=v$n[1],id=v$id[1],reps=nrow(v),t(c(means,ratios,features)))
  }))
  a <- a[order(a$n,a$id),]
  write.csv(a,file.path(base_dir,paste0(domain,"-summary.csv")),row.names=FALSE)
  cols <- grep("_vs_.*(?<!_se)$",names(a),value=TRUE,perl=TRUE)
  m <- aggregate(a[c(cols,"extend")],list(n=a$n),median)
  write.csv(m,file.path(base_dir,paste0(domain,"-medians.csv")),row.names=FALSE)
  print(m,digits=3,row.names=FALSE)
  print(aggregate(a["base"],list(n=a$n),length),row.names=FALSE)
  a
}

u <- read.csv(file.path(raw_dir,"unit.csv.gz"))
d <- merge(u,subset(read.csv("../splines/sim/audit/runs.csv"),s=="unit"),by=c("n","id","rep"))
stopifnot(nrow(d)==2880,all(table(d$id,d$n)==120),!anyDuplicated(d[c("n","id","rep")]))
unit <- summarize(d,"unit",c("base","wide","fine_base","fine_wide","oracle","fine_oracle",
                            "Fancy","BR","Wand","Reg"),
                  list(c("base","oracle"),c("base","fine_oracle"),c("fine_base","base"),
                       c("wide","base"),c("fine_wide","wide"),c("oracle","fine_oracle"),
                       c("base","Fancy"),c("base","BR"),c("base","Wand"),c("base","Reg"),
                       c("fine_wide","base"),c("fine_wide","fine_oracle"),c("fine_wide","Fancy"),
                       c("fine_wide","Reg"),c("fine_wide","Wand"),c("fine_wide","BR")))
if(!"unit" %in% commandArgs(TRUE)){
  keys <- c("n","id","rep","seed")
  l <- read.csv(file.path(raw_dir,"line.csv.gz"))
  old <- rbind(read.csv("sim/bd/small-runs.csv"),read.csv("sim/bd/runs.csv"))
  cv <- read.csv("sim/bd/cv-runs.csv.gz")
  d <- merge(merge(l,old,by=keys,suffixes=c("",".stored")),cv,by=keys)
  stopifnot(nrow(d)==53000,!anyDuplicated(d$seed),max(abs(d$oracle-d$oracle.stored))<1e-10)
  cat("max oracle discrepancy",max(abs(d$oracle-d$oracle.stored)),"\n")
  line <- summarize(d,"line",c("base","wide","oracle","CV","SJ","FD","BR","Wand","RMG"),
                    list(c("base","oracle"),c("wide","oracle"),c("CV","oracle"),
                         c("wide","base"),c("base","CV"),c("base","SJ"),
                         c("base","FD"),c("base","BR"),c("base","Wand"),c("base","RMG")))
}
