# Penalized histograms: least squares contrast + Lam * (energy of h in the cosine frequencies above m).
# Rscript oracle/sim/penalized/study.R [cores]
source("oracle/sim/penalized/setup.R")
one <- function(name,n,G,Lams,seed,starts){ law <- get(name); draw <- law$draw; cdf <- law$cdf; norm2 <- law$norm2
  set.seed(seed); x <- draw(n); u <- (0:G)/G; cN <- as.double(c(0,cumsum(tabulate(pmin(floor(x*G)+1,G),G)))); cF <- cdf(u)
  M <- 60; E <- function(m) if(m<1) matrix(0,G+1,0) else sapply(seq_len(m), function(k) sqrt(2)*sin(pi*k*u)/(pi*k))  # integrals of the cosines
  ck <- sapply(1:(2*M), function(k) mean(sqrt(2)*cos(pi*k*x))); j <- 1:M
  m <- which.min(c(0,cumsum(-ck[j]^2+2*(1+ck[2*j]/sqrt(2)-ck[j]^2)/(n-1))))-1                    # m: unbiased risk
  S <- E(m)
  coef <- function(cut){ h <- diff(cN[cut+1])/n/diff(u[cut+1]); as.vector(crossprod(S[cut[-1]+1,,drop=FALSE]-S[cut[-length(cut)]+1,,drop=FALSE], h)) }
  loss <- function(cut){ N <- diff(cN[cut+1])/n; w <- diff(u[cut+1]); sum(N^2/w)-2*sum(N/w*diff(cF[cut+1]))+norm2 }
  crit <- function(cut,Lam){ N <- diff(cN[cut+1])/n; w <- diff(u[cut+1]); e <- sum(N^2/w); -e+Lam*(e-1-sum(coef(cut)^2)) }
  int <- function(cc) u+as.vector(S%*%cc); orc <- path(cN,cF,n,1,1)
  pil <- path(cN,int(ck[seq_len(m)]),n,1,1)
  run <- function(Lam,start){ cc <- switch(start, pilot=ck[seq_len(m)], one=rep(0,m), wrong=-ck[seq_len(m)]); old <- Inf
    for(it in 1:60){ cut <- path(cN,int(cc),n,Lam-1,Lam); v <- crit(cut,Lam); if(v>old-1e-12) break; old <- v; cc <- coef(cut) }
    c(loss(cut), v, length(cut)-1, it) }
  r <- expand.grid(start=starts, Lam=Lams, stringsAsFactors=FALSE)
  z <- t(mapply(run, r$Lam, r$start)); data.frame(density=name, r, n=n, m=m, loss=z[,1], crit=z[,2], I=law$I, bins=z[,3], its=z[,4],
    oracle=loss(orc), pilot=loss(pil), crit_oracle=sapply(r$Lam,function(L) crit(orc,L)), crit_onebin=-1)
}
L <- c(1.5,3,10,100); all <- c("pilot","one","wrong")
plan <- list(list("kinks",1e3,2000,L,all,150), list("kinks",1e4,6000,L,"pilot",40), list("kinks",1e5,14000,c(3,10,100),"pilot",6),
  list("cosine",1e3,2000,L,"pilot",150), list("cosine",1e4,6000,L,"pilot",40), list("cosine",1e5,14000,c(3,10,100),"pilot",6))
jobs <- do.call(c, lapply(plan, function(p) lapply(seq_len(p[[6]]), function(r) c(p,r))))
jobs <- jobs[order(-sapply(jobs, `[[`, 3))]
out <- do.call(rbind, parallel::mclapply(jobs, function(p) one(p[[1]],p[[2]],p[[3]],p[[4]],31000000+p[[7]],p[[5]]), mc.cores=cores, mc.preschedule=FALSE))
write.csv(out, "oracle/sim/penalized/study-frequency.csv", row.names=FALSE)
a <- aggregate(cbind(loss,oracle,pilot,bins,m,worse_than_oracle=crit>crit_oracle,worse_than_one=crit> -1+1e-9)~start+Lam+n+density+I, out, mean)
a$ratio <- a$loss/a$oracle; a$ratio_pilot <- a$pilot/a$oracle; a$scaled <- a$loss*a$n^(2/3)/a$I; a$oracle_scaled <- a$oracle*a$n^(2/3)/a$I
print(a[,c("density","n","Lam","start","ratio","ratio_pilot","scaled","oracle_scaled","bins","m","worse_than_oracle","worse_than_one")],digits=3,row.names=FALSE)
