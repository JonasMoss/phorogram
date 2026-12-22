# Whole-line honest histogram. Plain R fallback, optional C++ acceleration
# via dyn.load() of the compiled paths.cpp library. Cells are [left,right).
line_grid <- function(x,unit=1,origin=0,M=ceiling(2*length(x)^(1/12)),
                      k=ceiling(4*length(x)^(5/12))){
 n <- length(x)
 stopifnot(n>=2,is.numeric(x),all(is.finite(x)),is.finite(unit),unit>0,
           is.finite(origin),M>=1,k>=1,M==floor(M),k==floor(k))
 step <- unit/k
 g <- 2*M*k
 t <- origin+((-M*k):(M*k))*step
 stopifnot(length(t)==g+1,all(diff(t)>0))
 j <- findInterval(x,t)
 N <- c(0,cumsum(tabulate(j,nbins=g)))
 # The right exterior starts at t[g+1]. The left exterior ends at t[1].
 h <- unit*n^(-1/3)
 z <- c((x[j==0]-t[1])/h,(x[j>g]-t[g+1])/h)
 if(any(abs(z)>=2^52)) stop("Tail index cannot be represented reliably")
 idx <- floor(z)
 key <- unique(idx)
 cnt <- tabulate(match(idx,key),nbins=length(key))
 left <- ifelse(key<0,t[1],t[g+1])+h*key
 right <- ifelse(key<0,t[1],t[g+1])+h*(key+1)
 stopifnot(all(right>left),sum(cnt)+N[g+1]==n)
 list(t=t,N=N,n=n,step=step,k=k,M=M,unit=unit,
      tail=data.frame(left,right,count=cnt,height=cnt/(n*h)),tail_width=h)
}

line_mass <- function(x,grid,b){
 stopifnot(is.finite(b),b>0)
 # Zero-padded linear convolution. Keep offsets up to at least 8 SDs.
 h <- grid$step
 r <- max(grid$k,ceiling(8*b/h))
 t <- grid$t
 m <- length(t)-1
 ext <- c(t[1]-rev(seq_len(r))*h,t,t[m+1]+seq_len(r)*h)
 p <- tabulate(findInterval(x,ext),nbins=m+2*r)/grid$n
 a <- abs((-r):r)
 w <- pnorm((.5-a)*h/b)-pnorm((-.5-a)*h/b)
 L <- 2^ceiling(log2(m+4*r))
 pad <- function(z)c(z,numeric(L-length(z)))
 q <- Re(fft(fft(pad(p))*fft(pad(w)),inverse=TRUE))/L
 q <- q[2*r+seq_len(m)]
 stopifnot(min(q)>-1e-11,sum(q)<1+1e-10)
 c(0,cumsum(pmax(0,q)))
}

line_path <- function(grid,target,block=Inf,fast=is.loaded("whole_dp")){
 m <- length(grid$t)-1
 stopifnot(length(target)==m+1,all(is.finite(target)),all(diff(target)>=-1e-12),
           block>=1)
 # Optional forced knots every 'block' cells. Default optimizes entire core.
 emp <- grid$N/grid$n
 cuts <- 0L
 for(a in seq(0,m-1,by=min(block,m))){
  len <- min(block,m-a)
  ix <- a+seq_len(len+1)
  E <- emp[ix]; Q <- target[ix]
  if(fast){
   parent <- .C("whole_dp",as.integer(len),as.double(E),as.double(Q),
                parent=integer(len+1))$parent
  }else{
   d <- parent <- numeric(len+1)
   for(j in 2:(len+1)){
    i <- seq_len(j-1)
    p <- E[j]-E[i]
    val <- d[i]+p*(p-2*(Q[j]-Q[i]))/(j-i)
    b <- which.min(val)
    d[j] <- val[b]
    parent[j] <- b-1
   }
  }
  v <- integer(len); j <- len; l <- 0
  while(j>0){
   l <- l+1
   v[l] <- j
   j <- parent[j+1]
  }
  cuts <- c(cuts,a+rev(v[seq_len(l)]))
 }
 cuts+1L
}

# Default to the unmodified, full-sample R selector. The bounded choices
# below reproduce earlier pilot experiments.
line_bw <- function(x,grid,method=c("sj","log","fixed","sj1000","sj_core")){
 method <- match.arg(method)
 if(method=="sj")return(list(b=stats::bw.SJ(x),fallback=FALSE))
 rate <- log(exp(1)*grid$n)*grid$n^(-1/3)
 b <- .34*grid$unit*rate
 fallback <- FALSE
 if(method!="fixed"){
   scale <- min(sd(x),IQR(x)/1.349)
   if(is.finite(scale) && scale>0) b <- .34*scale*rate
   if(method %in% c("sj_core","sj1000")){
    v <- x[x>=grid$t[1] & x<tail(grid$t,1)]
    nb <- if(method=="sj_core") max(1000,ceiling(16*sqrt(grid$n))) else 1000
    sj <- tryCatch(bw.SJ(v,nb=nb,method="ste"),error=function(e)NA_real_)
    if(is.finite(sj) && sj>0) b <- sj else fallback <- TRUE
   }
 }
 list(b=max(.005*grid$unit*rate,min(b,2*grid$unit*rate)),fallback=fallback)
}

whole_hist <- function(x,method=c("sj","log","fixed","sj1000","sj_core"),bandwidth=NULL,
                       unit=1,origin=0,...){
 grid <- line_grid(x,unit=unit,origin=origin,...)
 bw <- if(is.null(bandwidth)) line_bw(x,grid,match.arg(method)) else
        list(b=bandwidth,fallback=FALSE)
 ix <- line_path(grid,line_mass(x,grid,bw$b))
 t <- grid$t[ix]; count <- diff(grid$N[ix])
 list(core=data.frame(left=head(t,-1),right=tail(t,-1),count,
                      height=count/(length(x)*diff(t))),
      tail=grid$tail,tail_width=grid$tail_width,bandwidth=bw$b,
      fallback=bw$fallback,n=length(x))
}

