# Equal pilot blocks on [0,1], [0,Inf) or R. Store occupied children only.
# Score k + T/(6*k^2). In a tie choose the smaller integer.
child_count <- function(T){
  k <- pmax(1,floor((T/3)^(1/3)))
  k + as.numeric(T > 6*k^2*(k+1)^2/(2*k+1))
}

local_hist <- function(x,support=c("unit","positive","real"),unit=1,b=NULL){
  support <- match.arg(support)
  n <- length(x)
  stopifnot(is.numeric(x),n>=1,all(is.finite(x)),length(unit)==1,
            is.finite(unit),unit>0)
  if(support!="real") stopifnot(all(x>=0))
  if(support=="unit") stopifnot(all(x<=1),unit==1)
  if(is.null(b)) b <- max(2,round(n^.2))
  stopifnot(length(b)==1,is.finite(b),b>=2,b==floor(b))
  h <- unit/b
  u <- x/h
  if(any(abs(u)>=2^52)) stop("Block indices exceed safe precision")
  j <- floor(u)
  if(support=="unit") j <- pmin(j,b-1)
  id <- sort(unique(j))
  ix <- match(j,id)
  N <- as.double(tabulate(ix,length(id)))
  getN <- function(i)c(0,N)[1+match(i,id,nomatch=0)]
  left <- getN(id-1)
  right <- getN(id+1)
  L <- support=="real" | id>0
  R <- support!="unit" | id<b-1
  T <- (L*(N-left)^2+R*(N-right)^2)/(L*(N+left)+R*(N+right))
  k <- child_count(T)
  start <- c(0,head(cumsum(k),-1))
  code <- start[ix]+pmin(k[ix]-1,floor((u-j)*k[ix]))
  z <- rle(sort(code))
  i <- findInterval(z$values,start)
  width <- h/k[i]
  list(block=id,children=k,start=start,code=z$values,
       left=h*(id[i]+(z$values-start[i])/k[i]),width=width,
       height=z$lengths/(n*width),count=z$lengths,h=h,b=b,support=support)
}

local_density <- function(fit,x){
  u <- x/fit$h
  j <- floor(u)
  if(fit$support=="unit") j[x==1 & !is.na(x)] <- fit$b-1
  i <- match(j,fit$block)
  k <- fit$children[i]
  code <- fit$start[i]+pmin(k-1,floor((u-j)*k))
  y <- c(0,fit$height)[1+match(code,fit$code,nomatch=0)]
  y[is.na(x)] <- NA_real_
  y
}
