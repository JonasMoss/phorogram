source("sim/methods.R")
args <- commandArgs(TRUE)
reps <- if(length(args)) as.integer(args[1]) else 200L
sizes <- if(length(args)>1) as.integer(args[-1]) else c(1024,4096,16384)
stopifnot(reps>=2,all(sizes>=1024))
seed <- 240631
out <- "sim/results"
dir.create(out,showWarnings=FALSE)
one <- function(x,law,P,M) {
  th <- pilot(x); pr <- pilot(x,TRUE)
  same <- hist_fit(x[-seq_len(pr$L)],grid(length(pr$y)))
  sel <- select_models(x); kd <- cosine_kde(x)
  stopifnot(abs(trap(sel$spline$t,sel$spline$y)-1)<1e-7,min(sel$spline$y)>=0)
  fits <- list(Theorem=th,Practical=pr,Pooled=pilot(x,TRUE,pooled=TRUE),Matched=same,BR=sel$br,HistCV=sel$cv)
  ise <- c(vapply(fits,hist_ise,0,law=law),
    Spline=linear_ise(sel$spline,law),KDEcv=linear_ise(kd,law,P,M))
  stopifnot(all(is.finite(ise)),all(ise > -1e-8))
  data.frame(method=names(ise),ise=pmax(ise,0),
    intervals=c(vapply(fits,function(z)length(z$y),1L),sel$spline_m,NA),
    bandwidth=c(rep(NA,7),kd$bw),row.names=NULL)
}
results <- list()
for (i in seq_along(laws)) {
  law <- laws[[i]]; name <- names(laws)[i]
  t <- grid(2047); P <- diff(law$cdf(t)); M <- diff(law$moment(t))
  for(n in sizes) {
    set.seed(seed+1000000L*i+n)
    dat <- do.call(rbind,lapply(seq_len(reps),function(j)
      cbind(rep=j,one(law$draw(n),law,P,M))))
    results[[length(results)+1]] <- cbind(target=name,n=n,dat)
    cat(name,n,'done\n')
  }
}
raw <- do.call(rbind,results)
write.csv(raw,file.path(out,"runs.csv"),row.names=FALSE)
summ <- do.call(rbind,lapply(split(raw,list(raw$target,raw$n,raw$method),drop=TRUE),function(z)
  data.frame(z[1,c("target","n","method")],mise=mean(z$ise),se=sd(z$ise)/sqrt(reps),
             med=median(z$ise),mean_intervals=mean(z$intervals),mean_bw=mean(z$bandwidth))))
write.csv(summ,file.path(out,"summary.csv"),row.names=FALSE)
diffs <- do.call(rbind,lapply(split(raw,list(raw$target,raw$n),drop=TRUE),function(z) {
  D <- z$ise[z$method=="Practical"]-z$ise[z$method=="Matched"]
  E <- z$ise[z$method=="Pooled"]-z$ise[z$method=="Practical"]
  data.frame(z[1,c("target","n")],practical_minus_matched=mean(D),se_matched=sd(D)/sqrt(reps),pooled_minus_practical=mean(E),se_pooled=sd(E)/sqrt(reps))
}))
write.csv(diffs,file.path(out,"paired.csv"),row.names=FALSE)
writeLines(c(R.version.string,paste("replicates",reps),paste("root seed",seed),
             paste("sizes",paste(sizes,collapse=", "))),file.path(out,"settings.txt"))


