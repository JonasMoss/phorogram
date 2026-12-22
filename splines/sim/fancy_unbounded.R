# Source sim/boundary.R first for edge_fit and edge_inverse.
# Occupied tails are stored by distance in bins from the adaptive core.
fancy_unbounded <- function(x,support=c("real","positive"),unit=NULL,center=NULL){
 support <- match.arg(support)
 half <- support=="positive"
 n <- length(x)
 stopifnot(is.numeric(x),n>0,all(is.finite(x)),!half || all(x>=0))
 if(is.null(unit)){
   s <- 4*IQR(x)
   unit <- if(s>0) 2^round(max(-log2(n),min(log2(n),log2(s)))) else 1
 }
 stopifnot(length(unit)==1,is.finite(unit),unit>0)
 if(is.null(center)) center <- if(half) 0 else unit*round(max(-n,min(n,median(x)/unit)))
 stopifnot(length(center)==1,is.finite(center),!half || center==0)
 z <- (x-center)/unit
 R <- max(1,ceiling(log(n+1)/4))
 lo <- if(half) 0 else -R
 inside <- z>=lo & z<R
 v <- z[inside]-lo
 K <- 2*max(2,round(2*n^.2))
 L <- R-lo
 F <- K*tabulate(pmin(K*L,1+floor(v*K)),K*L)/n
 strength <- function(F,b){
   d <- (2*b*diff(sqrt(F+3*b/(8*n))))^2
   (pmax(0,(c(d[1],d)+c(d,tail(d,1)))/2-2*b^3/n)/6)^(1/3)
 }
 U <- (strength(F,K)+rep(strength(rowMeans(matrix(F,ncol=2,byrow=TRUE)),K/2),each=2))/2
 eta <- n^(-1/6)
 q <- (1-eta)*U+eta*max(1,mean(U))
 edge <- 0
 if(half){
   fit <- edge_fit(v[v<1/K]*K,n,1/K,q[1])
   q[1] <- fit$q
   edge <- fit$contrast
 }
 r <- n^(1/3)
 m <- max(1,round(r*sum(q)/K))
 t <- approx(c(0,cumsum(q))/sum(q),(0:length(q))/K,(0:m)/m,rule=2)$y
 if(edge!=0){
   i <- t<1/K
   t[i] <- edge_inverse(t[i]*K,edge)/K
 }
 t[c(1,m+1)] <- c(0,L)
 stopifnot(all(diff(t)>0))
 N <- tabulate(findInterval(v,t,all.inside=TRUE),m)
 a <- z[!inside]
 j <- floor((a-ifelse(a<lo,lo,R))*r)
 if(any(abs(j)>=2^52)) stop("Tail cell indices exceed safe floating-point precision")
 tailfit <- rle(sort(j))
 list(unit=unit,center=center,lo=lo,hi=R,t=t,y=N/(n*unit*diff(t)),
      tail_index=tailfit$values,tail_y=tailfit$lengths*r/(n*unit),r=r,
      breaks=center+unit*(lo+t),support=support)
}
fancy_density <- function(fit,x){
 z <- (x-fit$center)/fit$unit
 y <- numeric(length(x))
 i <- !is.na(z) & z>=fit$lo & z<fit$hi
 y[i] <- fit$y[findInterval(z[i]-fit$lo,fit$t,all.inside=TRUE)]
 a <- z[!i]
 j <- floor((a-ifelse(a<fit$lo,fit$lo,fit$hi))*fit$r)
 y[!i] <- c(0,fit$tail_y)[1+match(j,fit$tail_index,nomatch=0)]
 y[is.na(x)] <- NA_real_
 y
}
