source("sim/jh_laws.R")
source("sim/boundary.R")
# Exhaustive integer grid as a check on the historical shared shortlist.
br_dense <- function(x){
 n <- length(x)
 m <- seq_len(128)
 score <- vapply(m,function(j){
  a <- tabulate(1L+pmin(j-1L,floor(j*x)),j)
  a <- a[a>0]
  j-1+log(j)^2.5-sum(a*log(a*j/n))
 },0)
 hist_fit(x,grid(which.min(score)))
}
rows <- list()
for(k in ids){
 law <- law_jh(k)
 t <- grid(2047); P <- diff(law$cdf(t)); M <- diff(law$moment(t))
 for(n in c(50,100,200,500,1000,2000,5000,10000)){
  set.seed(309827+100000*k+n)
  a <- replicate(200,{
   x <- law$draw(n)
   b <- bin_scale_hist(x)
   z <- select_models(x)
   d <- br_dense(x)
   stopifnot(abs(sum(diff(b$t)*b$y)-1)<1e-9)
   h <- list(C1=b,BR=z$br,Dense=d,Matched=hist_fit(x,grid(length(b$y))),HistCV=z$cv)
   c(vapply(h,hist_ise,0,law=law),Spline=linear_ise(z$spline,law),KDE=linear_ise(cosine_kde(x),law,P,M),bins=length(b$y),dense_bins=length(d$y))
  })
  stopifnot(all(is.finite(a)),min(a)>-1e-8)
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,rep=1:200,t(a))
 }
 cat(k,"done\n")
}
write.csv(do.call(rbind,rows),"sim/jh/default_runs.csv",row.names=FALSE)
source("sim/default_report.R")
