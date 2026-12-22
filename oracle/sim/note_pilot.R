# Unit interval. Run Rscript sim/note_pilot.R from the project root.
pilot_mass <- function(count,b){
  G <- length(count)
  d <- c(0:G,(G-1):1)/G
  k <- exp(-.5*(d/b)^2)
  v <- c(count,rev(count))/sum(count)
  ans <- Re(fft(fft(v)*fft(k/sum(k)),inverse=TRUE))[seq_len(G)]/(2*G)
  stopifnot(abs(sum(ans)-1)<1e-10,min(ans)>-1e-12)
  ans
}

# Simultaneous shortest paths for pilot and true CDF on the same grid.
# True ISE evaluated for both selected paths.
compare_paths <- function(N,P,F,f2){
  G <- length(N)-1
  dp <- oracle <- risk <- numeric(G+1)
  for(j in 2:(G+1)){
    i <- seq_len(j-1)
    p <- N[j]-N[i]
    height <- G*p/(j-i)
    truth <- height*(p-2*(F[j]-F[i]))
    oracle[j] <- min(oracle[i]+truth)
    v <- dp[i]+height*(p-2*(P[j]-P[i]))
    a <- which.min(v)
    dp[j] <- v[a]
    risk[j] <- risk[a]+truth[a]
  }
  c(projected=risk[G+1]+f2,oracle=oracle[G+1]+f2)
}

study <- function(n,model,B){
  G <- 2^ceiling(log2(4*sqrt(n)))
  t <- (0:G)/G
  if(model=="linear"){
    f <- function(x) .5+x
    F <- function(x) .5*x*(1+x)
    draw <- function() sqrt(.25+2*runif(n))-.5
    f2 <- 13/12
  }else{
    f <- function(x) 1+.7*cos(2*pi*x)
    F <- function(x) x+.7*sin(2*pi*x)/(2*pi)
    draw <- function(){
      x <- runif(2*n)
      a <- x[runif(length(x))*1.7<f(x)]
      while(length(a)<n){
        x <- runif(n)
        a <- c(a,x[runif(n)*1.7<f(x)])
      }
      a[seq_len(n)]
    }
    f2 <- 1+.7^2/2
  }
  # Exact MISE for best deterministic equal-width histogram.
  mise <- function(m) {
    s <- sum(diff(F((0:m)/m))^2)
    f2-m*s+m*(1-s)/n
  }
  # m>n*(1+max f/n) cannot improve the one-bin risk for these two laws.
  # For either density, m*sum(p^2)<=f2, hence risk >= (m-f2)/n.
  best <- mise(1)
  m <- 2
  while((m-f2)/n<best){
    best <- min(best,mise(m))
    m <- m+1
  }
  out <- t(replicate(B,{
    x <- draw()
    count <- tabulate(1+floor(x*G),G)
    stopifnot(sum(count)==n)
    b <- .34*sd(x)*log(exp(1)*n)*n^(-1/3)
    p <- pilot_mass(count,b)
    v <- compare_paths(c(0,cumsum(count)/n),c(0,cumsum(p)),F(t),f2)
    c(v,pilot=f2+G*sum(p*(p-2*diff(F(t)))),equal=best)
  }))
  stopifnot(all(out[,1]>=out[,2]-1e-10),min(out)>-1e-10)
  data.frame(model,n,G,rep=seq_len(B),out)
}

if(sys.nframe()==0){
 set.seed(14903)
 z <- do.call(rbind,lapply(c("linear","cosine"),function(m)
   do.call(rbind,lapply(c(256,4096,65536),study,model=m,B=200))))
 write.csv(z,"sim/note_pilot.csv",row.names=FALSE)
 print(aggregate(cbind(projected,oracle,pilot,equal)~model+n,z,mean),digits=4)
}
