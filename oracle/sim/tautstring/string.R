# The taut string in base R. x: distinct observations, eps: half width of the tube.
# Returns the knots and honest bin heights. Quadratic in the worst case, fast in practice.
taut_string <- function(x, eps){
  t <- sort(x); n <- length(t); F <- (seq_len(n)-1)/(n-1)   # F runs from 0 to 1, linear between observations
  lo <- F-eps; up <- F+eps; lo[c(1,n)] <- up[c(1,n)] <- F[c(1,n)]
  k <- 1; y <- 0; K <- 1; Y <- 0; side <- 0                 # last knot, its height, all knots, wall of each knot
  while(k<n){
    L <- -Inf; U <- Inf; i <- k                             # slopes that still fit through the tube
    repeat{
      i <- i+1; a <- (lo[i]-y)/(t[i]-t[k]); b <- (up[i]-y)/(t[i]-t[k])
      if(a>U){ k <- iU; y <- up[k]; s <- 1; break }         # must bend up: knot on the upper wall
      if(b<L){ k <- iL; y <- lo[k]; s <- -1; break }        # must bend down: knot on the lower wall
      if(a>=L){ L <- a; iL <- i }
      if(b<=U){ U <- b; iU <- i }
      if(i==n){ k <- n; y <- 1; s <- 0; break }             # straight to the end
    }
    K <- c(K,k); Y <- c(Y,y); side <- c(side,s)
  }
  list(t=t[K], S=Y, side=side, slope=diff(Y)/diff(t[K]), h=diff(F[K])/diff(t[K]), x=t, F=F, eps=eps)
}
