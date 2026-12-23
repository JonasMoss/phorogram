# Run from oracle/, after dyn.load of spline.cpp and sim/whole/paths.cpp.
source("sim/whole/hist.R")

spline_menu <- function(x, left, width, extra=2L) {
  n <- length(x)
  stopifnot(n>=2, all(is.finite(x)), width>=1, width==as.integer(width),
            left==as.integer(left), extra>=0, extra==as.integer(extra))
  k <- 0L
  while (2^(3*(k+1))<=n) k <- k+1L
  m <- width*2^(k+extra)
  stopifnot(m < 2^30, max(abs(c(left,left+width)))*2^(k+extra) < 2^30)
  z <- .C("spline_menu",as.double(x),as.integer(n),as.integer(left),
          as.integer(width),k,as.integer(extra),scores=double(k+extra+1),
          winner=integer(2),nodes=double(2*(m+1)))
  stopifnot(all(is.finite(z$scores)))
  models <- lapply(1:2,function(b){
    j <- 2^z$winner[b]
    list(j=j, q=z$nodes[(b-1)*(m+1)+seq_len(width*j+1)])
  })
  list(base=models[[1]],wide=models[[2]],scores=z$scores,k=k)
}

# Exact integral of a linear spline from its left endpoint to each grid knot.
# The two grids need not be nested.
spline_mass <- function(model, g) {
  q <- model$q
  m <- length(q)-1L
  s <- c(0,cumsum(q[-1]+q[-length(q)]))
  z <- (0:g)*m/g
  i <- pmin(floor(z),m-1)
  u <- z-i
  (s[i+1]+u*(2*q[i+1]+u*(q[i+2]-q[i+1])))/(2*model$j)
}

# The empirical pilot can be signed. The C++ path routine only uses the
# nonnegative sum of squared deviations, valid also for signed cell means.
spline_path <- function(emp,target) {
  g <- length(emp)-1L
  stopifnot(length(target)==g+1L,all(is.finite(target)))
  a <- .C("whole_dp",g,as.double(emp),as.double(target),p=integer(g+1L))$p
  at <- g+1L
  path <- integer(at)
  i <- 0L
  while (at>1L) {
    i <- i+1L
    path[i] <- at
    at <- a[at]+1L
  }
  c(1L,rev(path[seq_len(i)]))
}

spline_hist <- function(x, domain=c("line","unit"), wide=FALSE, resolution=1L) {
  domain <- match.arg(domain)
  n <- length(x)
  stopifnot(resolution>=1, resolution==as.integer(resolution))
  if(domain=="line"){
    r <- ceiling(2*n^(1/12))
    tab <- line_grid(x,M=r,k=resolution*ceiling(4*n^(5/12)))
    model <- spline_menu(x,-r,2*r)
    N <- tab$N
    t <- tab$t
    exterior <- tab$tail
  }else{
    stopifnot(all(0<=x & x<1))
    model <- spline_menu(x,0,1)
    g <- resolution*2^model$k*(model$k+1)
    t <- (0:g)/g
    N <- c(0,cumsum(tabulate(findInterval(x,t),nbins=g)))
    exterior <- NULL
  }
  q <- if(wide) model$wide else model$base
  ix <- spline_path(N/n,spline_mass(q,length(t)-1L))
  cnt <- diff(N[ix])
  list(core=data.frame(left=t[ix[-length(ix)]],right=t[ix[-1]],
                       count=cnt,height=cnt/(n*diff(t[ix]))),
       tail=exterior,j=q$j,scores=model$scores,n=n)
}
