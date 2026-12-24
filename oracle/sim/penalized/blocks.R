# The penalty of notes/penalized-sharp.md with blockwise affine trends in place of the cosines.
# k equal blocks, dimension 2k. k minimizes the unbiased risk estimate of the blockwise affine fit, 1<=k<=n^(1/3)/2.
# b = n^(1/3)/(2k), Lam = 4 b, bins of length at most b^(1/4) n^(-1/3) (cap) or no bound (free). Block edges are bin edges.
# The fit is the exact minimizer on the grid (blocks.c). Rscript oracle/sim/penalized/blocks.R [cores] [n or density ...]
args <- commandArgs(TRUE); source("oracle/sim/penalized/setup.R")
for(s in c("penalized/blocks","tautstring/string01")){ f <- paste0("oracle/sim/",s,".c"); so <- file.path(tempdir(),paste0(basename(s),.Platform$dynlib.ext))
  file.copy(f,tempdir()); stopifnot(system2("R",c("CMD","SHLIB","-o",so,file.path(tempdir(),basename(f))),stdout=FALSE,stderr=FALSE)==0); dyn.load(so) }
wave <- list(cdf=function(x) x+.8*sin(4*pi*x)/(4*pi), norm2=1+.8^2/2, I=integrate(function(x) ((1+.8*cos(4*pi*x))*abs(3.2*pi*sin(4*pi*x)))^(2/3),0,1,rel.tol=1e-8,subdivisions=1000)$value,
  draw=function(n){ x <- runif(3*n); x <- x[runif(3*n)*1.8<1+.8*cos(4*pi*x)]; if(length(x)<n) wave$draw(n) else x[1:n] })
numeric_law <- function(d,cdf,draw){ u <- (seq_len(2e6)-.5)/2e6; y <- d(u); g <- abs(diff(y))*2e6; list(cdf=cdf,norm2=mean(y^2),I=mean(((y[-1]+y[-2e6])/2*g)^(2/3)),draw=draw) }
bumps <- local({ q <- c(.6,.4); m <- c(.3,.7); s <- c(.08,.1); P <- function(x) q[1]*pnorm(x,m[1],s[1])+q[2]*pnorm(x,m[2],s[2]); z <- P(1)-P(0)      # normal mixture on [0,1]
  numeric_law(function(x) (q[1]*dnorm(x,m[1],s[1])+q[2]*dnorm(x,m[2],s[2]))/z, function(x) (P(x)-P(0))/z,
    function(n){ i <- 1+(runif(2*n)>q[1]); x <- rnorm(2*n,m[i],s[i]); x <- x[x>0&x<1]; x[1:n] }) })
expo <- numeric_law(function(x) 3*exp(-3*x)/(1-exp(-3)), function(x) (1-exp(-3*x))/(1-exp(-3)), function(n) -log(1-runif(n)*(1-exp(-3)))/3)
isum <- function(t,N,law){ w <- diff(t); sum(N^2/w)-2*sum(N/w*diff(law$cdf(t)))+law$norm2 }          # loss, N: shares of the data
trend_score <- function(x,k){ n <- length(x); b <- pmin(floor(x*k),k-1); z <- sqrt(12*k)*(x*k-b-.5); i <- factor(b,0:(k-1))
  N <- tabulate(b+1,k); s <- as.vector(rowsum(c(z,rep(0,k)),c(b,0:(k-1)))); v <- k*n+sum(z^2)          # sums of the basis functions and of their squares
  v/n^2-(k*sum(N^2)+sum(s^2)-v)/(n*(n-1)) }
trend_k <- function(x) which.min(sapply(seq_len(max(1,floor(length(x)^(1/3)/2+1e-9))), function(k) trend_score(x,k)))
trend_fit <- function(x,k,Lam,cap,G){                     # list of bin edges, counts, criterion
  n <- length(x); g <- as.integer(ceiling(G/k-1e-9)); W <- min(g,max(1,floor(cap*k*g+1e-9))); M <- tabulate(pmin(floor(x*k*g)+1,k*g),k*g); t <- 0; N <- NULL; v <- 0; calls <- 0
  for(b in seq_len(k)){ cN <- as.double(c(0,cumsum(M[(b-1)*g+seq_len(g)]))); cc <- sqrt(12*Lam*k^3)/(k*g)/n
    z <- cc*sum(M[(b-1)*g+seq_len(g)]*(seq_len(g)-.5-g/2))                                             # the slope of the data
    o <- .C("block",g,cN,(Lam-1)*k*g/n^2,cc,as.integer(W),z,integer(g+1),0L,0,0L); cut <- rev(o[[7]][seq_len(o[[8]])])
    t <- c(t,(b-1)/k+cut[-1]/(k*g)); N <- c(N,diff(cN[cut+1])); v <- v+o[[9]]-Lam*k*(cN[g+1]/n)^2; calls <- calls+o[[10]] }
  list(t=t,N=N/n,crit=v,calls=calls) }
pinned <- function(x,k,G,law){ g <- as.integer(ceiling(G/k-1e-9)); n <- length(x); M <- c(0,cumsum(tabulate(pmin(floor(x*k*g)+1,k*g),k*g))); u <- (0:(k*g))/(k*g); cF <- law$cdf(u); s <- 0
  for(b in seq_len(k)){ i <- (b-1)*g+0:g+1; h <- length(i); a <- as.double(M[i]-M[i[1]]); q <- path_raw(a,cF[i]-cF[i[1]],n,k*g); s <- s+q }; s+law$norm2 }
path_raw <- function(cN,cg,n,cells){ G <- length(cN)-1L; o <- .C("path",G,cN,as.double(cg),as.double(n),cells/G,cells/G,G,integer(G+1),0L,double(G+1),integer(G+1)); o[[10]][G+1] }
cos_rule <- function(x,u,cN){ n <- length(x); G <- length(u)-1; T <- n^(1/3); k <- seq_len(floor(T+1e-9)); s <- sapply(k, function(j){ v <- sqrt(2)*cos(pi*j*x); c(sum(v), sum(v^2)) })
  m <- which.min(k/n-cumsum((s[1,]^2-s[2,])/(n*(n-1)))); cos_m <<- m; b <- T/m; W <- floor(b^(1/4)/T*G); Lam <- 4*b; S <- sapply(seq_len(m), function(j) sqrt(2)*sin(pi*j*u)/(pi*j))
  coef <- function(cut){ h <- diff(cN[cut+1])/n/diff(u[cut+1]); as.vector(crossprod(S[cut[-1]+1,,drop=FALSE]-S[cut[-length(cut)]+1,,drop=FALSE], h)) }
  crit <- function(cut){ N <- diff(cN[cut+1])/n; w <- diff(u[cut+1]); e <- sum(N^2/w); -e+Lam*(e-1-sum(coef(cut)^2)) }
  cc <- s[1,seq_len(m)]/n; old <- Inf; for(it in 1:60){ cut <- path(cN,u+as.vector(S%*%cc),n,Lam-1,Lam,W); v <- crit(cut); if(v>old-1e-12) break; old <- v; cc <- coef(cut) }; cut }
smooth_loss <- function(x,law,m,k){                       # loss of the smooth part itself: P_m dF_n and the blockwise affine fit
  n <- length(x); u <- (0:2e5)/2e5; p <- diff(law$cdf(u)); z <- (u[-1]+u[-length(u)])/2
  a <- sapply(seq_len(m), function(j) sqrt(2)*c(sum(p*cos(pi*j*z)),mean(cos(pi*j*x))))
  B <- function(y,w){ b <- pmin(floor(y*k),k-1); f <- factor(b,0:(k-1)); c(sqrt(k)*tapply(w,f,sum,default=0),sqrt(12*k)*tapply(w*(y*k-b-.5),f,sum,default=0)) }
  c0 <- B(z,p); c1 <- B(x,rep(1/n,n)); c(cosine=sum((a[1,]-a[2,])^2)+law$norm2-1-sum(a[1,]^2), trend=sum((c0-c1)^2)+law$norm2-sum(c0^2)) }
kde_cdf <- function(cN,u,h){ G <- length(u)-1; n <- cN[G+1]; p <- diff(cN)/n; mid <- (u[-1]+u[-(G+1)])/2; F <- u      # reflected Gaussian kernel
  for(j in seq_len(ceiling(6/(pi*h)))) F <- F+2*sum(p*cos(pi*j*mid))*exp(-(pi*j*h)^2/2)*sin(pi*j*u)/(pi*j); F }
one <- function(name,n,G,seed){
  set.seed(seed); law <- get(name); x <- law$draw(n); u <- (0:G)/G; cN <- as.double(c(0,cumsum(tabulate(pmin(floor(x*G)+1,G),G)))); cF <- law$cdf(u); T <- n^(1/3)
  L <- function(cut) isum(u[cut+1],diff(cN[cut+1])/n,law); W <- min(G,ceiling(12/T*G)); k <- trend_k(x); b <- T/(2*k)
  tm <- system.time(cap <- trend_fit(x,k,4*b,b^(1/4)/T,G))[[3]]; free <- trend_fit(x,k,4*b,1,G)
  xs <- c(0,sort(x),1); o <- .C("string01",as.integer(n+2),xs,c(0,seq_len(n)/n-n^-.5,1),c(0,(seq_len(n)-1)/n+n^-.5,1),integer(n+2),double(n+2),integer(n+2),0L); stopifnot(max(o[[5]])==n+1); i <- seq_len(o[[8]])
  reg <- min(sapply(seq_len(ceiling(4*T)), function(r) isum((0:r)/r,tabulate(pmin(floor(x*r)+1,r),r)/n,law)))
  cr <- L(cos_rule(x,u,cN)); sm <- smooth_loss(x,law,cos_m,k)
  data.frame(density=name,n=n,I=law$I,k=k,m=cos_m,smooth_trend=sm[["trend"]],smooth_cosine=sm[["cosine"]],Lam=4*b,oracle=L(path(cN,cF,n,1,1,W)),trend_cap=isum(cap$t,cap$N,law),trend_free=isum(free$t,free$N,law),pinned_oracle=pinned(x,k,G,law),
    cosine=cr,kde=L(path(cN,kde_cdf(cN,u,bw.SJ(x)),n,1,1,W)),string=isum(xs[o[[5]][i]+1],diff(o[[6]][i])-n^-.5*diff(o[[7]][i]),law),regular_oracle=reg,
    bins=length(cap$N),bins_free=length(free$N),longest_free=max(diff(free$t))*T,calls=cap$calls/k,sec=tm)
}
if(sys.nframe()==0L){
  plan <- list(c(1e3,2000,200), c(1e4,8000,100), c(1e5,20000,24), c(1e6,40000,6)); sizes <- suppressWarnings(as.numeric(args[-1])); laws <- args[-1][is.na(sizes)]; sizes <- sizes[!is.na(sizes)]
  if(length(sizes)) plan <- Filter(function(p) p[1] %in% sizes, plan); if(!length(laws)) laws <- c("cosine","wave","kinks","bumps","expo")
  jobs <- do.call(c, lapply(laws, function(d) do.call(c, lapply(plan, function(p) lapply(seq_len(p[3]), function(r) list(d,p[1],p[2],32000000+r))))))
  jobs <- jobs[order(-sapply(jobs, `[[`, 2))]
  out <- do.call(rbind, parallel::mclapply(jobs, function(j) do.call(one,j), mc.cores=cores, mc.preschedule=FALSE))
  f <- "oracle/sim/penalized/blocks.csv"; if(length(args)>1 && file.exists(f)){ old <- read.csv(f); out <- rbind(old[!paste(old$n,old$density) %in% paste(out$n,out$density),],out) }
  write.csv(out[order(out$density,out$n),],f,row.names=FALSE)
  rules <- c("trend_cap","trend_free","pinned_oracle","cosine","kde","string","regular_oracle","smooth_trend","smooth_cosine")
  print(do.call(rbind, lapply(split(out,list(out$n,out$density)), function(d) if(nrow(d)) data.frame(density=d$density[1],n=d$n[1],N=nrow(d),oracle=mean(d$oracle)*d$n[1]^(2/3)/d$I[1],
    lapply(d[rules],function(z) mean(z)/mean(d$oracle)),k=mean(d$k),sec=mean(d$sec),calls=mean(d$calls)))),digits=3,row.names=FALSE)
}
