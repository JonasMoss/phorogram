# The high-frequency penalty with other smooth spaces: cosines, Legendre polynomials, cosines together with x and x^2.
# All spaces hold the constants. m: number of further functions, chosen by the unbiased risk estimate, m<=n^(1/3).
# Lam = 4 b, bins of length at most b^(1/4) n^(-1/3), b = n^(1/3)/m, algorithm of section 6 of notes/penalized-sharp.md.
# Samples as in blocks.R. Rscript oracle/sim/penalized/bases.R [cores] [n or density ...]
src <- parse("oracle/sim/penalized/blocks.R"); for(e in src[-length(src)]) eval(e)
legendre <- function(x,m,anti=FALSE){                     # orthonormal on [0,1], degrees 1..m, or their integrals from 0
  t <- 2*x-1; P <- matrix(1,length(x),m+2); P[,2] <- t; for(j in seq_len(m)) P[,j+2] <- ((2*j+1)*t*P[,j+1]-j*P[,j])/(j+1)
  j <- seq_len(m); if(anti) sweep(P[,j+2,drop=FALSE]-P[,j,drop=FALSE],2,2*sqrt(2*j+1),"/") else sweep(P[,j+1,drop=FALSE],2,sqrt(2*j+1),"*") }
cosines <- function(x,m,anti=FALSE) if(anti) sapply(seq_len(m), function(j) sqrt(2)*sin(pi*j*x)/(pi*j)) else sapply(seq_len(m), function(j) sqrt(2)*cos(pi*j*x))
plus <- function(x,m,anti=FALSE){                         # x, x^2, cos(pi x), ..., orthonormalized in this order
  M <- 64; q <- local({ b <- (seq_len(M*8)-.5)/(M*8); g <- c(-1,1)*sqrt(3/5); as.vector(outer(c(g[1],0,g[2])/(2*M*8),b,"+")) }); w <- rep(c(5,8,5)/18,M*8)/(M*8)   # Gauss points
  raw <- function(y,a) if(a) cbind(y^2/2-y/2,y^3/3-y/3,if(m>2) cosines(y,m-2,TRUE)) else cbind(y-.5,y^2-1/3,if(m>2) cosines(y,m-2))
  R <- chol(crossprod(sqrt(w)*raw(q,FALSE)[,seq_len(m),drop=FALSE])); raw(x,anti)[,seq_len(m),drop=FALSE]%*%backsolve(R,diag(m)) }
rule <- function(basis,x,u,cN){
  n <- length(x); G <- length(u)-1; T <- n^(1/3); top <- floor(T+1e-9); s <- matrix(0,2,top)
  for(i in split(seq_len(n),(seq_len(n)-1)%/%5e4)){ v <- basis(x[i],top); s <- s+rbind(colSums(v),colSums(v^2)) }
  sc <- cumsum(s[2,]/n^2-(s[1,]^2-s[2,])/(n*(n-1))); m <- which.min(sc); b <- T/m; W <- floor(b^(1/4)/T*G); Lam <- 4*b; S <- basis(u,m,TRUE)
  coef <- function(cut){ h <- diff(cN[cut+1])/n/diff(u[cut+1]); as.vector(crossprod(S[cut[-1]+1,,drop=FALSE]-S[cut[-length(cut)]+1,,drop=FALSE], h)) }
  crit <- function(cut){ N <- diff(cN[cut+1])/n; w <- diff(u[cut+1]); e <- sum(N^2/w); -e+Lam*(e-1-sum(coef(cut)^2)) }
  cc <- s[1,seq_len(m)]/n; old <- Inf; for(it in 1:60){ cut <- path(cN,u+as.vector(S%*%cc),n,Lam-1,Lam,W); v <- crit(cut); if(v>old-1e-12) break; old <- v; cc <- coef(cut) }
  list(cut=cut,m=m,c=s[1,seq_len(m)]/n,score=sc[m]) }
one <- function(name,n,G,seed){
  set.seed(seed); law <- get(name); x <- law$draw(n); u <- (0:G)/G; cN <- as.double(c(0,cumsum(tabulate(pmin(floor(x*G)+1,G),G)))); cF <- law$cdf(u); T <- n^(1/3)
  L <- function(cut) isum(u[cut+1],diff(cN[cut+1])/n,law); z <- (0:1e4)/1e4; p <- diff(law$cdf(z)); mid <- (z[-1]+z[-length(z)])/2
  r <- lapply(list(cosine=cosines,legendre=legendre,plus=plus), function(B){ a <- rule(B,x,u,cN); ct <- as.vector(crossprod(B(mid,a$m),p))
    c(loss=L(a$cut),m=a$m,smooth=sum((a$c-ct)^2)+law$norm2-1-sum(ct^2),score=a$score) })
  i <- which.min(sapply(r,`[[`,"score"))                 # the same score chooses the basis too
  data.frame(density=name,n=n,I=law$I,oracle=L(path(cN,cF,n,1,1,min(G,ceiling(12/T*G)))),t(unlist(r)),pick=names(r)[i],pick.loss=r[[i]][["loss"]]) }
if(sys.nframe()==0L){
  plan <- list(c(1e3,2000,200), c(1e4,8000,100), c(1e5,20000,24), c(1e6,40000,6)); sizes <- suppressWarnings(as.numeric(args[-1])); laws <- args[-1][is.na(sizes)]; sizes <- sizes[!is.na(sizes)]
  if(length(sizes)) plan <- Filter(function(p) p[1] %in% sizes, plan); if(!length(laws)) laws <- c("cosine","wave","bumps","expo","kinks")
  jobs <- do.call(c, lapply(laws, function(d) do.call(c, lapply(plan, function(p) lapply(seq_len(p[3]), function(r) list(d,p[1],p[2],32000000+r))))))
  jobs <- jobs[order(-sapply(jobs, `[[`, 2))]
  out <- do.call(rbind, parallel::mclapply(jobs, function(j) do.call(one,j), mc.cores=cores, mc.preschedule=FALSE))
  f <- "oracle/sim/penalized/bases.csv"; if(length(args)>1 && file.exists(f)){ old <- read.csv(f); out <- rbind(old[!paste(old$n,old$density) %in% paste(out$n,out$density),],out) }
  write.csv(out[order(out$density,out$n),],f,row.names=FALSE)
  print(do.call(rbind, lapply(split(out,list(out$n,out$density),drop=TRUE), function(d){ m <- mean(d$oracle); se <- function(v) sd(v-d$oracle*mean(v)/m)/m/sqrt(nrow(d))
    data.frame(density=d$density[1],n=d$n[1],N=nrow(d),lapply(d[c("cosine.loss","legendre.loss","plus.loss","pick.loss")],function(v) mean(v)/m),se_leg=se(d$legendre.loss),se_plus=se(d$plus.loss),se_pick=se(d$pick.loss),picks=paste(table(factor(d$pick,c("cosine","legendre","plus"))),collapse="/"),
      lapply(d[c("cosine.smooth","legendre.smooth","plus.smooth")],function(v) mean(v)/m),lapply(d[c("cosine.m","legendre.m","plus.m")],mean)) })),digits=3,row.names=FALSE)
}
