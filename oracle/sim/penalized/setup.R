# Penalized histograms: least squares contrast + Lam * (energy of h in the cosine frequencies above m).
# Common part of study.R and rule.R.
cores <- as.integer(commandArgs(TRUE)[1]); if(is.na(cores)) cores <- 1
so <- file.path(tempdir(), paste0("fit", .Platform$dynlib.ext)); file.copy("oracle/sim/penalized/fit.c", tempdir())
stopifnot(system2("R", c("CMD","SHLIB","-o",so,file.path(tempdir(),"fit.c")), stdout=FALSE, stderr=FALSE)==0); dyn.load(so)
kinks <- local({ X <- c(0,.2,.35,.7,1); Y <- c(.3,1.8,.6,1.6,.4); Y <- Y/sum(diff(X)*(head(Y,-1)+Y[-1])/2)   # piecewise linear
  sl <- diff(Y)/diff(X); C0 <- c(0,cumsum(diff(X)*(head(Y,-1)+Y[-1])/2))
  list(cdf=function(x){ i <- pmin(findInterval(x,X),length(sl)); d <- x-X[i]; C0[i]+Y[i]*d+sl[i]*d^2/2 },
    norm2=sum(diff(X)*(head(Y,-1)^2+head(Y,-1)*Y[-1]+Y[-1]^2)/3),
    I=sum(sapply(seq_along(sl), function(i) integrate(function(x) ((Y[i]+sl[i]*(x-X[i]))*abs(sl[i]))^(2/3),X[i],X[i+1])$value)),
    draw=function(n){ i <- sample.int(length(sl),n,TRUE,diff(C0)); a <- Y[i]; s <- sl[i]; X[i]+(-a+sqrt(a^2+2*s*runif(n)*diff(C0)[i]))/s }) })
cosine <- list(cdf=function(x) x+.8*sin(2*pi*x)/(2*pi), norm2=1+.8^2/2,                      # 1 + 0.8 cos(2 pi x)
  I=integrate(function(x) ((1+.8*cos(2*pi*x))*abs(1.6*pi*sin(2*pi*x)))^(2/3),0,1,rel.tol=1e-8)$value,
  draw=function(n){ x <- runif(3*n); x <- x[runif(3*n)*1.8<1+.8*cos(2*pi*x)]; if(length(x)<n) cosine$draw(n) else x[1:n] })
path <- function(cN,cg,n,a,b,W=length(cN)-1){ G <- length(cN)-1L; o <- .C("path",G,cN,cg,as.double(n),as.double(a),as.double(b),as.integer(W),integer(G+1),0L,double(G+1),integer(G+1)); rev(o[[8]][seq_len(o[[9]])]) }
