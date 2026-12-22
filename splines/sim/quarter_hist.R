# Recommended histogram. Source sim/boundary.R first.
# A scan of four consecutive cells assesses curvature at three scales.
# 'binomial' is the original Bonferroni rule. 'risk' uses 11/4 and
# 'risk_finite' uses the finite-n derivative-risk score. Only the
# binomial rule uses alpha. 'budget' shares the cost of one uncorrected
# derivative-risk decision across the scan. See quarter-budget.md.
# All rules retain the coarse grid on zero counts.
# 'fixed' uses the original resolution. 'global' applies the finest hit
# everywhere. 'local' changes only the base cells touched by a hit.
# Return a logical flag per window. A fair binomial tail weighted by
# 33 + 79 D^2/T is evaluated by summation by parts, with one tail and
# one point mass. Symmetry cancels the two-sided factor in the comparison.
quarter_budget <- function(mid,ends,n,scans,order=1L){
  # Two balanced sign groups on 4, 8 or 16 cells. See spline-knots.md.
  stopifnot(length(order)==1,order %in% 1:3)
  a <- 4^order
  num <- (3*a-1)*n-(a-1)
  den <- a*(n+1)
  total <- c(112,1984,127)[order]
  slope <- c(79,1789,64+59.02795704289747)[order]
  t <- mid+ends
  j <- pmax(mid,ends)
  keep <- den*(mid-ends)^2 > num*t
  if(scans==1 || !any(keep))return(keep)
  t <- t[keep]
  j <- j[keep]
  # First upper-tail count satisfying the strict finite-sample split.
  j0 <- floor((t+sqrt((num*t)/den))/2)+1
  weight <- function(k){
    total*pbinom(k-1,t,.5,lower.tail=FALSE)+slope*(k/t)*(2*k-t-1)*dbinom(k,t,.5)
  }
  keep[keep] <- scans*weight(j)<=weight(j0)
  keep
}

quarter_hist <- function(x,support=c("unit","positive","real"),
                         mode=c("local","global","fixed"),alpha=.05,
                         rule=c("budget","binomial","risk","risk_finite")){
  support <- match.arg(support)
  mode <- match.arg(mode)
  rule <- match.arg(rule)
  bounded <- support=="unit"
  n <- length(x)
  stopifnot(n>=3,is.numeric(x),all(is.finite(x)),support=="real" || all(x>=0),
            !bounded || all(x<=1))
  if(rule=="binomial")stopifnot(length(alpha)==1,alpha>0,alpha<1)
  unit <- if(bounded) 1 else 4*IQR(x)
  center <- if(support=="real")median(x) else 0
  stopifnot(is.finite(unit),unit>0)
  z <- (x-center)/unit
  R <- if(bounded) 1 else max(1,ceiling(log(n+1)/4))
  lo <- if(support=="real") -R else 0
  L <- R-lo
  inside <- if(bounded) rep(TRUE,n) else z>=lo & z<R
  v <- z[inside]-lo
  K <- 2*max(2,round(2*n^.2))
  B <- L*K
  res <- c(1L,2L,4L,8L)
  M <- max(res)
  # One tabulation, then aggregate adjacent pairs.
  j <- if(bounded) pmax(1,ceiling(v*K*M)) else pmin(B*M,1+floor(v*K*M))
  counts <- vector("list",5)
  counts[[5]] <- as.numeric(tabulate(j,B*M))
  for(i in 4:1)counts[[i]] <- colSums(matrix(counts[[i+1]],2))
  level <- rep(1L,B)
  scans <- sum(B*res[-1]-3)
  hits <- integer(3)
  if(mode!="fixed")for(i in 2:4){
    a <- counts[[i+1]]
    u <- seq_len(length(a)-3)
    mid <- a[u+1]+a[u+2]
    ends <- a[u]+a[u+3]
    if(rule=="binomial"){
      # Conditional two-sided binomial tail under an affine density.
      p <- 2*pbinom(pmin(mid,ends),mid+ends,.5)
      h <- u[p<=alpha/scans]
    }else if(rule=="budget"){
      h <- u[quarter_budget(mid,ends,n,scans)]
    }else{
      # Compare by multiplication so empty windows and ties do not split.
      lhs <- 4*(mid-ends)^2
      T <- mid+ends
      h <- if(rule=="risk") u[lhs>11*T] else u[(n+1)*lhs>(11*n-3)*T]
    }
    hits[i-1] <- length(h)
    if(length(h)){
      touched <- unique((as.vector(base::outer(h-1,0:3,"+")) %/% res[i])+1)
      level[touched] <- i
    }
  }
  if(mode=="global")level[] <- max(level)
  # Piecewise choice of the *paired* pilot resolution, preserving nested
  # intensities on a common grid. Only compute the levels actually needed.
  strength <- function(i){
    b <- K*2^(i-2)
    d <- (2*b*diff(sqrt((counts[[i]]+3/8)*b/n)))^2
    (pmax(0,(c(d[1],d)+c(d,d[length(d)]))/2-2*b^3/n)/6)^(1/3)
  }
  top <- max(level)
  mult <- res[top]
  g <- K*mult
  U <- numeric(L*g)
  which_level <- rep(level,each=mult)
  for(i in unique(level)){
    piece <- (strength(i+1)+rep(strength(i),each=2))/2
    use <- which_level==i
    U[use] <- rep(piece,each=mult/res[i])[use]
  }
  eta <- n^(-1/6)
  q <- (1-eta)*U+eta*max(1,mean(U))
  dl <- dr <- 0
  hl <- 1/(K*res[level[1]])
  hr <- 1/(K*res[level[B]])
  r <- n^(1/3)
  if(support!="real" && (!bounded || round(r*mean(q))>1)){
    edge <- edge_fit(if(bounded) v[v<=hl]/hl else v[v<hl]/hl,n,hl,q[1])
    q[seq_len(round(hl*g))] <- edge$q
    dl <- edge$contrast
    if(bounded){
      edge <- edge_fit((1-v[v>1-hr])/hr,n,hr,q[length(q)])
      q[length(q)+1-seq_len(round(hr*g))] <- edge$q
      dr <- edge$contrast
    }
  }
  m <- max(1,round(r*sum(q)/g))
  t <- approx(c(0,cumsum(q))/sum(q),(0:length(q))/g,(0:m)/m,rule=2)$y
  if(dl!=0){i <- t<hl; t[i] <- hl*edge_inverse(t[i]/hl,dl)}
  if(dr!=0){i <- t>1-hr; t[i] <- 1-hr*edge_inverse((1-t[i])/hr,dr)}
  t[c(1,m+1)] <- c(0,L)
  N <- tabulate(findInterval(v,t,left.open=bounded,all.inside=TRUE),m)
  a <- z[!inside]
  j <- floor((a-ifelse(a<lo,lo,R))*r)
  if(any(abs(j)>=2^52))stop("Tail cell indices exceed safe floating-point precision")
  tf <- rle(sort(j))
  y <- N/(n*unit*diff(t))
  breaks <- center+unit*(lo+t)
  tail_y <- tf$lengths*r/(n*unit)
  stopifnot(all(diff(t)>0),all(diff(breaks)>0),all(is.finite(c(y,tail_y,breaks))))
  list(unit=unit,center=center,lo=lo,hi=R,t=t,y=y,tail_index=tf$values,
       tail_y=tail_y,r=r,breaks=breaks,support=support,multiplier=res[level],hits=hits)
}
