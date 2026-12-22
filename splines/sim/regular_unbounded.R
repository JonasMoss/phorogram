# Sparse equal-width histograms, cells [j*h,(j+1)*h), origin zero.
sparse_cells <- function(x,h){
  stopifnot(is.finite(h),h>0)
  j <- floor(x/h)
  if(any(abs(j)>=2^52)) stop("Grid indices exceed safe floating-point precision")
  z <- rle(sort(j))
  list(index=z$values,count=as.double(z$lengths))
}

slope_energy <- function(z,half){
  u <- z$count
  # Include both transitions across gaps, without allocating empty cells.
  gap <- diff(z$index)>1
  v <- sum((diff(u)[!gap])^2)+sum(u[-1][gap]^2+u[-length(u)][gap]^2)
  edge <- half && z$index[1]==0
  if(!edge) v <- v+u[1]^2
  v+u[length(u)]^2-2*sum(u)+if(edge) u[1] else 0
}

regular_unbounded <- function(x,support=c("real","positive"),unit=NULL){
  support <- match.arg(support)
  half <- support=="positive"
  n <- length(x)
  stopifnot(is.numeric(x),n>=2,all(is.finite(x)),!half || all(x>=0))
  if(is.null(unit)){
    s <- 4*IQR(x)
    unit <- if(s>0) 2^round(max(-log2(n),min(log2(n),log2(s)))) else 1
  }
  stopifnot(length(unit)==1,is.finite(unit),unit>0)
  k <- max(2,round(2*n^.2))
  T <- vapply(c(k,2*k),function(b){
    z <- sparse_cells(x,unit/b)
    b^3*slope_energy(z,half)/(n*(n-1))
  },0)
  a <- mean((pmax(0,T)/6)^(1/3))
  m <- max(1,round(n^(1/3)*(a+n^(-1/6)*max(0,1-a))))
  h <- unit/m
  z <- sparse_cells(x,h)
  c(z,list(width=h,height=z$count/(n*h),unit=unit,per_unit=m,support=support))
}

sparse_density <- function(fit,x){
  y <- c(0,fit$height)[1+match(floor(x/fit$width),fit$index,nomatch=0)]
  y[is.na(x)] <- NA_real_
  y
}
