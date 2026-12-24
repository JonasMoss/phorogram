# Is the loss of the taut string about 0.664 * int (f|f'|)^(2/3) * n^(-2/3)?
# auto: tube chosen by pmden. fixed: tube of half width n^(-1/2). Bins and modes are for fixed.
# Rscript oracle/sim/tautstring/constant.R [cores] [density ids]
source("oracle/sim/tautstring/lib.R")
cores <- as.integer(commandArgs(TRUE)[1]); if(is.na(cores)) cores <- 1
G <- 4^(2/3)*0.26355964          # 4^(2/3) Var(argmax W(t)-t^2)
lim <- list("11"=c(-9,9), "5"=c(-40,40), "4"=c(-40,40), "22"=c(-9,9))
nm <- c("11"="normal","5"="logistic","4"="Laplace","22"="skewed bimodal")
ids <- commandArgs(TRUE)[-1]; if(!length(ids)) ids <- names(lim)
out <- NULL
for(id in ids){
  law <- bd_law(as.numeric(id)); r <- rates(law$d, lim[[id]][1], lim[[id]][2])
  for(n in c(1e3,1e4,1e5)){
    reps <- c("1000"=400,"10000"=200,"1e+05"=60)[as.character(n)]
    z <- do.call(rbind, parallel::mclapply(seq_len(reps), function(i){
      set.seed(910000000+as.numeric(id)*1e6+log10(n)*1e4+i); x <- law$draw(n)
      a <- ts_auto(x, 60); b <- ts_fit(x, 1/sqrt(n))
      c(if(is.null(a)) NA else ise(a,law), ise(b,law), length(b$h), b$modes)}, mc.cores=cores))
    s <- n^(2/3)/r[["I"]]
    out <- rbind(out, data.frame(density=nm[[id]], n, reps, auto=mean(z[,1],na.rm=TRUE)*s, unfinished=sum(is.na(z[,1])), se=sd(z[,1],na.rm=TRUE)/sqrt(reps)*s,
      fixed=mean(z[,2])*s, se_fixed=sd(z[,2])/sqrt(reps)*s, grenander=G, regular=(3/4)^(2/3)*r[["R"]]^(1/3)/r[["I"]],
      bins=mean(z[,3]), bins_theory=2.10848*4^(-1/3)*r[["K"]]*n^(1/3), modes=mean(z[,4])))
    print(tail(out,1), digits=3)
  }
}
write.csv(out, if(length(ids)==4) "oracle/sim/tautstring/constant.csv" else sprintf("constant-%s.csv",ids[1]), row.names=FALSE)
