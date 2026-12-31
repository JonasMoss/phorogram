# Two checks for literature/taut-string.md. Rscript oracle/sim/tautstring/birge1997.R
source("oracle/sim/tautstring/string.R")
# 1. Birge (1997): convex envelope left of a mode, concave right of it, mode where the largest distance to F is least.
hull <- function(t,F,sgn){ k <- integer(0)                  # sgn=1: greatest convex minorant, -1: least concave majorant
  for(i in seq_along(t)){ while((m <- length(k))>1 && sgn*(F[k[m]]-F[k[m-1]])*(t[i]-t[k[m]]) >= sgn*(F[i]-F[k[m]])*(t[k[m]]-t[k[m-1]])) k <- k[-m]; k <- c(k,i) }
  k }
env <- function(t,F,j){ n <- length(t); a <- hull(t[1:j],F[1:j],1); b <- j-1+hull(t[j:n],F[j:n],-1); unique(c(a,b)) }
birge <- function(t,F){ d <- function(j,l){ s <- if(l) 1:j else j:length(t); k <- s[hull(t[s],F[s],if(l) 1 else -1)]; max(abs(F[s]-approx(t[k],F[k],t[s])$y)) }
  lo <- 2; hi <- length(t)-1; while(hi-lo>1){ m <- (lo+hi)%/%2; if(d(m,TRUE)<d(m,FALSE)) lo <- m else hi <- m }
  j <- c(lo,hi)[which.min(c(max(d(lo,TRUE),d(lo,FALSE)),max(d(hi,TRUE),d(hi,FALSE))))]; k <- env(t,F,j)
  list(t=t[k],h=diff(F[k])/diff(t[k]),d=max(d(j,TRUE),d(j,FALSE))) }
modes <- function(s) { u <- sign(diff(s$slope)); u <- u[u!=0]; sum(c(1,u)==1 & c(u,-1)==-1) }
at <- function(t,h,x) h[pmin(pmax(findInterval(x,t),1),length(h))]
set.seed(1); n <- 1000; out <- t(replicate(100,{
  x <- sort(rnorm(n)); F <- (0:(n-1))/(n-1); b <- birge(x,F)
  lo <- 0; hi <- .2; for(i in 1:22){ m <- (lo+hi)/2; if(modes(taut_string(x,m))>1) lo <- m else hi <- m }
  s <- taut_string(x,hi); m <- (x[-1]+x[-n])/2; w <- diff(x); B <- at(b$t,b$h,m); S <- at(s$t,s$slope,m); H <- at(s$t,s$h,m)
  G <- env(x,F,which.min(abs(x))); g <- at(x[G],diff(F[G])/diff(x[G]),m); f <- dnorm(m)
  c(half_distance=b$d/2, tube=hi, same=mean(abs(B-S)<1e-9*B), diff=sum(abs(B-S)*w), string=sum(abs(S-f)*w), string_counts=sum(abs(H-f)*w), birge=sum(abs(B-f)*w), known_mode=sum(abs(g-f)*w)) }))
cat("n=1000, normal, 100 samples: narrowest tube with one mode against Birge 1997\n"); print(round(rbind(mean=colMeans(out),se=apply(out,2,sd)/10),4))
cat("correlation of tube and half distance",cor(out[,1],out[,2]),"\n")
# 2. Flat density: loss * (n eps)^2 against 0.63^2 = 0.40 of Lifshits and Setterqvist (2014)
n <- 3e5; for(r in c(.05,.1)){ v <- replicate(4,{ s <- taut_string(runif(n),r/sqrt(n)); w <- diff(s$t); c(sum((s$slope-1)^2*w),sum((s$h-1)^2*w))*n*r^2 })
  cat("uniform, sqrt(n) eps =",r," string",round(mean(v[1,]),3),"(se",round(sd(v[1,])/2,3),") heights from counts",round(mean(v[2,]),3),"\n") }
