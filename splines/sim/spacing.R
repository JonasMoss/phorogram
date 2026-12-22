# Empirical least-squares contrast plus twice estimated sampling cost.
grid_penalty <- function(z,n) -sum(diff(z$t)*z$y^2)+2*sum(z$y)/n

select_spacing <- function(x,base,lambda=seq(0,1,by=.2)){
  fits <- lapply(lambda,function(l) shrink_hist(x,base,l))
  score <- vapply(fits,grid_penalty,0,n=length(x))
  i <- which.min(score)
  list(fit=fits[[i]],lambda=lambda[i])
}

# Nominal noise variance of the fine square-root slope in intensity-cubed units.
noise_weight <- function(n,K) K^3/(K^3+3*n)
