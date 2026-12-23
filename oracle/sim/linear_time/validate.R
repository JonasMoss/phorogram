# Rscript sim/linear_time/validate.R ../.lake/linear_spline.so, from oracle/
source("sim/linear_time/study.R")
dyn.load(commandArgs(TRUE)[1])

check <- function(x,l,w) {
  # Independent dense inverse and ordered-pair score with diagonal removed.
  model <- spline_menu(x,l,w)
  n <- length(x)
  for(e in seq_along(model$scores)){
    j <- 2^(e-1)
    m <- w*j
    H <- pmax(1-abs(outer((x-l)*j,0:m,"-")),0)
    H[x<l | x>=l+w,] <- 0
    A <- diag(c(2,rep(4,m-1),2))
    A[abs(row(A)-col(A))==1] <- 1
    A <- A/(6*j)
    W <- solve(A)
    q <- as.vector(W%*%colMeans(H))
    K <- H%*%W%*%t(H)
    diag(K) <- 0
    score <- sum(q*(A%*%q))-2*sum(K)/(n*(n-1))
    stopifnot(abs(score-model$scores[e])<1e-10)
    for(b in c("base","wide")){
      if(model[[b]]$j!=j) next
      stopifnot(max(abs(q-model[[b]]$q))<1e-10)
      g <- 17
      y <- spline_mass(model[[b]],g)
      # Split each interval at the actual spline knots for quadrature.
      t <- seq(l,l+w,length.out=g+1)
      knots <- l+(0:m)/j
      f <- approxfun(knots,q)
      area <- function(i){
        z <- c(t[i],knots[t[i]<knots & knots<t[i+1]],t[i+1])
        sum(diff(z)*(f(z[-1])+f(z[-length(z)]))/2)
      }
      stopifnot(max(abs(diff(y)-vapply(1:g,area,0)))<1e-10)
      p <- c(0,cumsum(tabulate(findInterval(x,t),g)))/n
      ix <- spline_path(p,y)
      # Reference DP without pruning, allowing decreasing target prefixes.
      d <- numeric(g+1)
      for(a in 2:(g+1)){
        i <- 1:(a-1)
        z <- p[a]-p[i]
        d[a] <- min(d[i]+z*(z-2*(y[a]-y[i]))/(a-i))
      }
      stopifnot(abs(sum(diff(p[ix])*(diff(p[ix])-2*diff(y[ix]))/diff(ix))-d[g+1])<1e-11)
    }
  }
}
set.seed(16051)
for(n in c(2,7,8,9,20,63,64,128)){
  check(runif(n),0,1)
  check(rcauchy(n),-2,4)
  check(sample(c(-4,-2,-1,0,.5,2,3),n,TRUE),-2,4)
  check(rep(3,n),-2,4)
}
cat("32 direct checks passed\n")

# Preserve binary64 samples for the independent rational checker.
dir.create("../.lake/spline-study",showWarnings=FALSE)
con <- file("../.lake/spline-study/inputs.bin","wb")
for(i in 1:24){
  law <- catalog$unit[[1+(i-1)%/%4]]
  n <- c(100,500,2000,10000)[1+(i-1)%%4]
  set.seed(572341+i)
  for(rep in 1:10) writeBin(as.double(law$draw(n)),con,endian="little")
}
close(con)
