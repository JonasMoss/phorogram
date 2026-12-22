# Combine the output of cv.R and compare with the other methods.
# Rscript sim/bd/cv-report.R [--final]   (--final checks completeness and writes files)
f <- list.files("../.lake/bd-cv","[.]csv$",full.names=TRUE)
cv <- do.call(rbind,lapply(f,read.csv)); final <- "--final" %in% commandArgs(TRUE)
runs <- rbind(read.csv("sim/bd/small-runs.csv"),read.csv("sim/bd/runs.csv"))
stopifnot(!anyDuplicated(cv$seed),max(abs(cv$err_oracle))<1e-12,sum(abs(cv$err_SJ)>1e-12)<=1,max(abs(cv$err_SJ))<1e-5)
d <- merge(runs,cv,by=c("id","n","rep","seed"))
labels <- c("4"="Laplace","5"="Logistic","6"="Cauchy","7"="Gumbel","10"="Symmetric Pareto","11"="Normal",
            "21"="Marronite","22"="Skewed bimodal","23"="Claw","24"="Smooth comb")
ratio <- function(a,b){ r <- mean(a)/mean(b); c(r,sd(a-r*b)/mean(b)/sqrt(length(a))) }
res <- do.call(rbind,lapply(split(d,list(d$id,d$n),drop=TRUE),function(g){
  m <- colMeans(g[c("CV","SJ","CV2","oracle","FD","Wand","BR","RMG")])
  a <- ratio(g$CV,g$oracle); b <- ratio(g$CV,g$SJ); s <- ratio(g$SJ,g$oracle)
  data.frame(id=g$id[1],label=labels[[as.character(g$id[1])]],n=g$n[1],reps=nrow(g),t(m),
    CV_oracle=a[1],CV_oracle_SE=a[2],SJ_oracle=s[1],SJ_oracle_SE=s[2],CV_SJ=b[1],CV_SJ_SE=b[2],
    CV2_CV=m[["CV2"]]/m[["CV"]],med_bw_cv=median(g$bw_cv),med_bw_sj=median(g$bw),
    bins_cv=mean(g$bins_cv),wins=m[["CV"]]<min(m[c("FD","Wand","BR","RMG")]),
    SJ_wins=m[["SJ"]]<min(m[c("FD","Wand","BR","RMG")]))
}))
res <- res[order(res$n,res$id),]
print(within(res[c("label","n","reps","CV_oracle","SJ_oracle","CV_SJ","CV_SJ_SE","CV2_CV","med_bw_cv","med_bw_sj","bins_cv","wins","SJ_wins")],
  {CV_SJ_SE<-signif(CV_SJ_SE,2)}),digits=3,row.names=FALSE)
med <- do.call(rbind,lapply(split(res,res$n),function(g) data.frame(n=g$n[1],CV_oracle=median(g$CV_oracle),SJ_oracle=median(g$SJ_oracle),
  CV_SJ=median(g$CV_SJ),FD=median(g$FD/g$CV),Wand=median(g$Wand/g$CV),BR=median(g$BR/g$CV),RMG=median(g$RMG/g$CV),
  CV_better_than_SJ=sum(g$CV_SJ<1),CV_wins=sum(g$wins),SJ_wins=sum(g$SJ_wins),of=nrow(g))))
print(med,digits=3,row.names=FALSE)
if(final){
  stopifnot(nrow(d)==nrow(runs))
  write.csv(cv[order(cv$id,cv$n,cv$rep),c("id","n","rep","seed","CV","bw_cv","bins_cv","CV2","bw_cv2")],gzfile("sim/bd/cv-runs.csv.gz"),row.names=FALSE)
  write.csv(res,"sim/bd/cv-summary.csv",row.names=FALSE)
  # Bootstrap whole trials within each setting, as in uncertainty.R.
  set.seed(20261222); B <- 1000
  boot <- function(g){ v <- as.matrix(g[c("CV","SJ","oracle")]); r <- nrow(v)
    m <- crossprod(replicate(B,tabulate(sample.int(r,r,TRUE),nbins=r)),v)
    cbind(m[,1]/m[,3],m[,2]/m[,3],m[,1]/m[,2]) }
  se <- t(sapply(split(d,d$n),function(e) apply(apply(simplify2array(lapply(split(e,e$id),boot)),c(1,2),median),2,sd)))
  cell <- function(x,s) sprintf(ifelse(s<.005,"%.2f\\,(%.3f)","%.2f\\,(%.2f)"),x,s)
  end <- " \\\\"
  writeLines(c(paste0(med$n," & ",cell(med$CV_oracle,se[,1])," & ",cell(med$SJ_oracle,se[,2])," & ",cell(med$CV_SJ,se[,3])," & ",med$CV_better_than_SJ,end),"\\bottomrule"),"note/cv-supplement.tex")
  sj <- read.csv("sim/bd/small-summary.csv")
  small <- c(20,50,100,250,1000)
  writeLines(c(sapply(small,function(k){ q <- sj[sj$n==k,]; m <- med[med$n==k,]
    paste0(k," & ",paste(sprintf("%.2f",c(m$CV_oracle,m$SJ_oracle,sapply(c("FD","Wand","BR","RMG"),function(z) median(q$ratio[q$method==z])))),collapse=" & "),end)}),"\\bottomrule"),"note/cv-table.tex")
  writeLines(c(sapply(unique(res$id),function(i){ q <- res[res$id==i,]
    paste0(q$label[1]," & ",paste(sapply(c(100,1000,4096,65536),function(k) sprintf("%.2f\\enspace %.2f",q$CV_oracle[q$n==k],q$SJ_oracle[q$n==k])),collapse=" & "),end)}),"\\bottomrule"),"note/cv-density.tex")
}
