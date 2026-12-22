source("sim/jh_laws.R")
runs <- read.csv("sim/jh/runs.csv")
source("sim/oracle.R")
stats <- bands <- list()
for(k in ids){
  law <- law_jh(k)
  u <- (1:1000-.5)/1000
  d <- (law$pdf(u+1e-6)-law$pdf(u-1e-6))/2e-6
  stopifnot(max(abs(oracle(k,u)-(d^2/(6*law$pdf(u)))^(1/3)))<.001)
  # Midpoint integration after a cosine substitution for endpoint poles.
  cdfq <- function(m) {
    t <- (1-cos(pi*grid(m)))/2
    list(t=t,y=c(0,cumsum(diff(t)*oracle(k,head(t,-1)+diff(t)/2))))
  }
  Q <- cdfq(120000)
  mass <- tail(Q$y,1)
  stopifnot(abs(mass-tail(cdfq(60000)$y,1))<1e-5)
  inv <- approxfun(Q$y/mass,Q$t,ties=mean)
  partition <- function(m){
    t <- inv(grid(m)); t[c(1,m+1)] <- c(0,1); t
  }
  for(n in unique(runs$n)){
    set.seed(572913+100000*k+n)
    m <- round(n^(1/3)*mass)
    tt <- partition(m)
    saved <- runs[runs$id==k & runs$n==n,]
    fit <- lapply(1:nrow(saved),function(j){
      x <- law$draw(n)
      b <- balanced_hist(x,TRUE)
      br <- select_models(x)$br
      stopifnot(abs(hist_ise(b,law)-saved$Ours[j])<1e-9,abs(hist_ise(br,law)-saved$BR[j])<1e-9)
      q <- b$q
      t <- approx(c(0,cumsum(q))/sum(q),grid(length(q)),grid(m),rule=2)$y
      t[c(1,m+1)] <- c(0,1)
      risk <- function(t) hist_ise(hist_fit(x,t),law)
      list(q=q,row=data.frame(id=k,n=n,rep=j,ours=length(b$y),br=length(br$y),oracle=m,raw=mass*n^(1/3),
          ise=saved$Ours[j],br_ise=saved$BR[j],count_only=risk(t),shape_only=risk(partition(length(b$y))),both=risk(tt)))
    })
    a <- sapply(fit,function(z) z$q)
    j <- length(stats)+1
    stats[[j]] <- do.call(rbind,lapply(fit,function(z)z$row))
    bands[[j]] <- data.frame(id=k,n=n,left=head(grid(nrow(a)),-1),right=tail(grid(nrow(a)),-1),
      t(apply(a,1,quantile,c(.1,.5,.9),names=FALSE)))
  }
  cat(k,"done\n")
}
write.csv(do.call(rbind,stats),"sim/jh/count_runs.csv",row.names=FALSE)
b <- do.call(rbind,bands)
names(b)[5:7] <- c("lo","median","hi")
write.csv(b,"sim/jh/bands.csv",row.names=FALSE)
