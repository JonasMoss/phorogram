# The grid step of pmden: with two observations closer than 1e-14 of the range the program spreads the observations of each
# cell of width mad/1000 evenly over the cell. f = 1/2+x, radius 1.137 n^{-1/2}, no squeezing.
# Run from the root of the repository: Rscript oracle/sim/tautstring-tube/grid.R n seed   (about 15 s for n = 2.5e7, 4 GB)
source("oracle/sim/tautstring-tube/tube.R")
a <- as.numeric(commandArgs(TRUE)); n <- a[1]; set.seed(a[2])
J <- integrate(function(x) (.5+x)^(2/3), 0, 1)$value
u <- runif(n)+runif(n)/2^32                       # finer than runif, so that ties are rare
x <- sort((sqrt(1+8*u)-1)/2); rm(u)
gap <- min(diff(x))/(x[n]-x[1]); d <- mad(x)/1000
loss <- function(x){                              # integral of (g-f)^2 over [0,1], times n^{2/3}/J
  F <- seq(0,1,length.out=n); e <- rep(1.137/sqrt(n),n); e[c(1,n)] <- 0
  h <- heights(vstring(x,F,e),x,F); t <- c(0,pmin(pmax(h$t,0),1),1); g <- c(0,h$g,0)
  P <- function(z,g) (.5+z-g)^3/3
  sum(P(t[-1],g)-P(t[-length(t)],g))*n^(2/3)/J }
before <- loss(x)
cell <- floor(x/d); r <- rle(cell)$lengths
x <- (cell+sequence(r)/rep(r+1,r))*d
cat(sprintf("%g,%d,%.2e,%s,%.3f,%.3f\n", n, a[2], gap, gap<1e-14, before, loss(x)))
