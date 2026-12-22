source("sim/jh_laws.R")
B <- 200
results <- list()
for(k in ids) {
  law <- law_jh(k)
  t <- grid(2047); P <- diff(law$cdf(t)); M <- diff(law$moment(t))
  for(n in c(1024,4096,16384)) {
    set.seed(572913+100000*k+n)
    a <- replicate(B,{
      x <- law$draw(n)
      b <- balanced_hist(x,TRUE)
      z <- select_models(x)
      h <- list(Ours=b,BR=z$br,HistCV=z$cv,Regular=hist_fit(x,grid(length(b$y))),
        Split=balanced_hist(x),Pooled=pilot(x,TRUE,pooled=TRUE),Practical=pilot(x,TRUE),Theorem=pilot(x))
      c(vapply(h,hist_ise,0,law=law),Spline=linear_ise(z$spline,law),
        KDE=linear_ise(cosine_kde(x),law,P,M))
    })
    stopifnot(all(is.finite(a)),min(a)>-1e-9)
    results[[length(results)+1]] <- data.frame(id=k,n=n,rep=seq_len(B),t(a))
  }
  cat(k,"done\n")
}
x <- do.call(rbind,results)
write.csv(x,file.path(out,"runs.csv"),row.names=FALSE)
source("sim/jh_report.R")
