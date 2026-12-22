source("sim/jh_laws.R")
source("sim/regular_plugin.R")
d <- read.csv("sim/jh/kogure_runs.csv")
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in unique(d$n)){
  z <- d[d$id==k & d$n==n,]
  set.seed(309827+100000*k+n)
  a <- t(vapply(z$bins,function(m){
    x <- law$draw(n)
    fit <- regular_plugin(x)
    w <- max(1,round(1/KernSmooth::dpih(x)))
    stopifnot(is.finite(w),abs(sum(fit$y*diff(fit$t))-1)<1e-9)
    c(Reg=hist_ise(fit,law),Wand=hist_ise(hist_fit(x,grid(w)),law),
      regbins=length(fit$y),wandbins=w,check2=hist_ise(hist_fit(x,grid(m)),law))
  },numeric(5)))
  stopifnot(all(abs(a[,"check2"]-z$Matched)<1e-9))
  rows[[length(rows)+1]] <- cbind(z[,c("id","n","rep","C1","Matched","BR","Dense","HistCV","K11","Spline","KDE","bins")],a[,1:4])
 }
 cat(k,"done\n")
}
write.csv(do.call(rbind,rows),"sim/jh/gain_runs.csv",row.names=FALSE)
