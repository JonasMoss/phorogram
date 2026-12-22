source("sim/jh_laws.R")
source("sim/boundary.R")
sizes <- c(50,100,200,500,1000,2000,5000,10000)
rows <- list()
for(k in ids){
 law <- law_jh(k)
 t <- grid(2047); P <- diff(law$cdf(t)); M <- diff(law$moment(t))
 for(n in sizes){
  set.seed(416218+100000*k+n)
  a <- replicate(200,{
   x <- law$draw(n)
   old <- boundary_hist(x)
   off <- boundary_hist(x,balanced_hist(x,TRUE,FALSE))
   full <- boundary_hist(x,balanced_hist(x,TRUE,FALSE,TRUE),full=TRUE)
   sh <- shrink_hist(x,full)
   eq <- shrink_hist(x,full,1)
   z <- select_models(x)
   stopifnot(length(sh$y)==length(full$y),abs(sum(diff(sh$t)*sh$y)-1)<1e-9)
   h <- list(original=old,off=off,full=full,shrink=sh,regular=eq,BR=z$br,HistCV=z$cv)
   c(vapply(h,hist_ise,0,law=law),Spline=linear_ise(z$spline,law),
     KDE=linear_ise(cosine_kde(x),law,P,M),bins=length(full$y))
  })
  stopifnot(all(is.finite(a)),min(a)>-1e-8)
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,rep=1:200,t(a))
 }
 cat(k,"done\n")
}
write.csv(do.call(rbind,rows),"sim/jh/grid_runs.csv",row.names=FALSE)
source("sim/grid_report.R")
