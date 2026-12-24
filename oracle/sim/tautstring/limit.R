# Numerical check of notes/taut-string-limit.md. Rscript oracle/sim/tautstring/limit.R [cores]
# The string on [0,1] in the tube F_n(x)-eps <= S(x) <= F_n(x-)+eps, tied at (0,0) and (1,1).
cores <- as.integer(commandArgs(TRUE)[1]); if(is.na(cores)) cores <- 1
so <- file.path(tempdir(), paste0("string01", .Platform$dynlib.ext))
file.copy("oracle/sim/tautstring/string01.c", tempdir())
stopifnot(system2("R", c("CMD","SHLIB","-o",so,file.path(tempdir(),"string01.c")), stdout=FALSE)==0); dyn.load(so)
string01 <- function(t, eps){                            # t: 0, the sorted sample, 1
  m <- length(t); n <- m-2
  o <- .C("string01", m, t, c(0,seq_len(n)/n-eps,1), c(0,(seq_len(n)-1)/n+eps,1), integer(m), double(m), integer(m), 0L)
  i <- seq_len(o[[8]]); K <- t[o[[5]][i]+1]; Y <- o[[6]][i]; side <- o[[7]][i]
  w <- diff(K); P <- diff(Y)-eps*diff(side)              # P: share of the data in the bin
  list(t=K, s=diff(Y)/w, h=P/w, side=side, P=P)
}
A <- .8                                                  # f = 1 + A cos(2 pi x): H^1, two monotone pieces
f <- function(x) 1+A*cos(2*pi*x); cdf <- function(x) x+A*sin(2*pi*x)/(2*pi); norm2 <- 1+A^2/2
draw <- function(n){ x <- runif(3*n); x <- x[runif(3*n)*(1+A)<f(x)]; if(length(x)<n) draw(n) else x[1:n] }
loss <- function(t,h) sum(h^2*diff(t))-2*sum(h*diff(cdf(t)))+norm2
I <- integrate(function(x) (f(x)*abs(2*pi*A*sin(2*pi*x)))^(2/3),0,1,rel.tol=1e-8)$value
g <- expand.grid(eps=c("0.5n^-2/3","1n^-2/3","2n^-2/3","4n^-2/3","8n^-2/3","0.5n^-1/2","1n^-1/2"), n=c(1e3,1e4,1e5,1e6), stringsAsFactors=FALSE)
reps <- c("1000"=2000,"10000"=500,"1e+05"=150,"1e+06"=40)
e <- function(s,n){ c <- as.numeric(sub("n.*","",s)); c*n^(if(grepl("2/3",s)) -2/3 else -1/2) }
out <- do.call(rbind, lapply(unique(g$n), function(n){
  G <- g[g$n==n,]
  z <- parallel::mclapply(seq_len(reps[as.character(n)]), function(r){ set.seed(77000000+r); x <- c(0,sort(draw(n)),1)
    sapply(G$eps, function(s){ a <- string01(x,e(s,n)); stopifnot(abs(sum(a$P)-1)<1e-9, all(abs(a$P*n-round(a$P*n))<1e-6))
      c(loss(a$t,a$s), loss(a$t,a$h), sum(diff(sign(diff(a$s)))!=0)) }) }, mc.cores=cores)
  z <- simplify2array(z); k <- n^(2/3)/I
  data.frame(n=n, eps=G$eps, slope=rowMeans(z[1,,])*k, histogram=rowMeans(z[2,,])*k,
    se=apply(z[2,,],1,sd)*k/sqrt(dim(z)[3]), extremes=rowMeans(z[3,,])) }))
write.csv(out,"oracle/sim/tautstring/limit.csv",row.names=FALSE); print(out,digits=3,row.names=FALSE)
