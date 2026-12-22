source("sim/jh_laws.R")
source("sim/boundary.R")
source("sim/spacing.R")
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in c(50,100,200,500,1000,2000,5000,10000)){
  set.seed(809541+100000*k+n)
  a <- replicate(200,{
   x <- law$draw(n)
   make <- function(eta) boundary_hist(x,balanced_hist(x,TRUE,FALSE,TRUE,eta),full=TRUE)
   old <- make(.15)
   b <- make(1/log(exp(1)*n))
   sel <- select_spacing(x,b)
   h <- list(original=shrink_hist(x,old),scheduled=shrink_hist(x,b),selected=sel$fit,
     raw=b,regular=shrink_hist(x,b,1),noise=shrink_hist(x,b,noise_weight(n,length(b$q))))
   c(vapply(h,hist_ise,0,law=law),lambda=sel$lambda)
  })
  stopifnot(all(is.finite(a)),min(a)>-1e-8)
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,rep=1:200,t(a))
 }
 cat(k,"done\n")
}
x <- do.call(rbind,rows)
write.csv(x,"sim/jh/spacing_runs.csv",row.names=FALSE)
source("sim/spacing_report.R")
