# The rule of Theorem 3 in notes/penalized-sharp.md. Everything is computed from the sample.
# mh minimizes m/n - sum_{k<=m} u_k over 1<=m<=n^(1/3), u_k the U-statistic for c_k^2. b = n^(1/3)/mh.
# Bins of length at most b^(1/4) n^(-1/3), Lam = 4 b. Rscript oracle/sim/penalized/rule.R [cores]
source("oracle/sim/penalized/setup.R")
one <- function(name,n,G,seed){
  set.seed(seed); law <- get(name); x <- law$draw(n); u <- (0:G)/G; cN <- as.double(c(0,cumsum(tabulate(pmin(floor(x*G)+1,G),G)))); cF <- law$cdf(u)
  T <- n^(1/3); k <- seq_len(floor(T+1e-9)); s <- sapply(k, function(j){ v <- sqrt(2)*cos(pi*j*x); c(sum(v), sum(v^2)) })
  uk <- (s[1,]^2-s[2,])/(n*(n-1)); m <- which.min(k/n-cumsum(uk)); b <- T/m; W <- floor(b^(1/4)/T*G); Lam <- 4*b
  S <- sapply(seq_len(m), function(j) sqrt(2)*sin(pi*j*u)/(pi*j))
  coef <- function(cut){ h <- diff(cN[cut+1])/n/diff(u[cut+1]); as.vector(crossprod(S[cut[-1]+1,,drop=FALSE]-S[cut[-length(cut)]+1,,drop=FALSE], h)) }
  loss <- function(cut){ N <- diff(cN[cut+1])/n; w <- diff(u[cut+1]); sum(N^2/w)-2*sum(N/w*diff(cF[cut+1]))+law$norm2 }
  crit <- function(cut){ N <- diff(cN[cut+1])/n; w <- diff(u[cut+1]); e <- sum(N^2/w); -e+Lam*(e-1-sum(coef(cut)^2)) }
  cc <- s[1,seq_len(m)]/n; old <- Inf
  for(it in 1:60){ cut <- path(cN,u+as.vector(S%*%cc),n,Lam-1,Lam,W); v <- crit(cut); if(v>old-1e-12) break; old <- v; cc <- coef(cut) }
  orc <- path(cN,cF,n,1,1,min(G,ceiling(12/T*G)))      # bins of the oracle: at most 12 n^(-1/3)
  data.frame(density=name,n=n,m=m,Lam=Lam,cap=W/G*T,loss=loss(cut),oracle=loss(orc),bins=length(cut)-1,its=it,I=law$I)
}
plan <- list(c(1e3,2000,200), c(1e4,8000,100), c(1e5,20000,24), c(1e6,40000,6))
jobs <- do.call(c, lapply(c("cosine","kinks"), function(d) do.call(c, lapply(plan, function(p) lapply(seq_len(p[3]), function(r) list(d,p[1],p[2],32000000+r))))))
jobs <- jobs[order(-sapply(jobs, `[[`, 2))]
out <- do.call(rbind, parallel::mclapply(jobs, function(j) do.call(one,j), mc.cores=cores, mc.preschedule=FALSE))
write.csv(out,"oracle/sim/penalized/rule.csv",row.names=FALSE)
print(do.call(rbind, lapply(split(out,list(out$n,out$density)), function(d) data.frame(density=d$density[1], n=d$n[1], samples=nrow(d),
  ratio=mean(d$loss)/mean(d$oracle), se=sd(d$loss-d$oracle*mean(d$loss)/mean(d$oracle))/mean(d$oracle)/sqrt(nrow(d)),
  oracle=mean(d$oracle)*d$n[1]^(2/3)/d$I[1], m=mean(d$m), T=d$n[1]^(1/3), Lam=mean(d$Lam), cap=mean(d$cap)))), digits=3, row.names=FALSE)
