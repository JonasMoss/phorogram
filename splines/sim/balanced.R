# Single split. Estimate knot intensity on two nested pilot grids.
balanced_hist <- function(x,reuse=FALSE,screen=TRUE,full=FALSE,eta=.15) {
  n <- length(x)
  if(full) stopifnot(reuse); L <- if(full) n else floor(n/5)
  N <- if(reuse) n else n-L
  k <- max(2,round(2*L^.2))
  train <- x[seq_len(L)]
  test <- if(reuse) x else x[-seq_len(L)]
  F <- hist_fit(train,grid(2*k))$y
  if (screen && L*mean((F-1)^2) <= qchisq(.99,2*k-1))
    return(c(hist_fit(test,c(0,1)),list(q=rep(N^(-1/3),2*k))))
  intensity <- function(f) {
    m <- length(f)
    # 4 (sqrt f)'^2 = f'^2/f. Subtract approximate noise variance.
    d <- (2*m*diff(sqrt(f+3*m/(8*L))))^2
    s <- (c(d[1],d)+c(d,tail(d,1)))/2
    (pmax(0,s-2*m^3/L)/6)^(1/3)
  }
  coarse <- rowMeans(matrix(F,ncol=2,byrow=TRUE))
  q <- (rep(intensity(coarse),each=2)+intensity(F))/2
  stopifnot(eta>0,eta<=1)
  q <- (1-eta)*q+eta*max(mean(q),1)
  m <- max(1,round(N^(1/3)*mean(q)))
  knots <- approx(c(0,cumsum(q))/sum(q),grid(2*k),xout=grid(m),rule=2)$y
  knots[c(1,m+1)] <- c(0,1)
  c(hist_fit(test,knots),list(q=q))
}
