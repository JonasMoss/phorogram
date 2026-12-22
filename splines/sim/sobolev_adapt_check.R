source("sim/spline_knots.R")
source("sim/sobolev_select.R")
source("sim/sobolev_adapt.R")
set.seed(512)
families <- c("histogram","linear","exponential","quadratic")
for(f in families){
  for(m in c(1,2,3,8,29,64)){
    t <- ((0:m)/m)^1.37
    x <- c(t,rep(.5,3),rbeta(50,.5,3))
    fast <- sobolev_fine_score(x,t,f)
    slow <- sobolev_score(x,t,f)
    stopifnot(abs(fast-slow)<1e-8*(1+abs(slow)))
  }
  for(x in list(c(0,.5,1),runif(65),rbeta(175,.4,3),rep(c(.101,.117),90))){
    fit <- sobolev_adapt(x,f)
    a <- fit$selection
    scores <- vapply(a$extra$cells,function(m)sobolev_score(x,(0:m)/m,f),0)
    stopifnot(abs(a$score-min(a$block$score,scores))<1e-7,
              abs(a$score-sobolev_score(x,fit$raw_t,f))<1e-7)
    mass <- if(f=="histogram")sum(diff(fit$t)*fit$y) else
      sum(vapply(seq_len(length(fit$t)-1),function(j)
        integrate(function(z)spline_density(fit,z),fit$t[j],fit$t[j+1],
                  abs.tol=1e-10)$value,0))
    stopifnot(abs(mass-1)<1e-8)
  }
  cat(f,"banded score, minimum over grids and unit mass passed.\n")
}
source("sim/sobolev_orders.R")
for(d in 4:6)for(m in c(1,4,21)){
  x <- c(0,1,rbeta(100,2,8))
  coef_fit <- order_project(order_fit(x,m,d))
  t <- (0:m)/m
  B <- function(y)splines::splineDesign(c(rep(0,d-1L),t,rep(1,d-1L)),y,ord=d)
  # Higher-order quadrature and independent dense B-spline design.
  q <- order_gauss(d+3L)
  Q <- B(as.vector(outer(q$z,0:(m-1L),"+"))/m)
  A <- crossprod(Q,Q*rep(q$w/m,m))
  X <- B(x)
  b <- colMeans(X)
  inv <- solve(A)
  sc <- -sum(b*(inv%*%b))+2*sum((X%*%inv)*X)/length(x)^2
  stopifnot(abs(coef_fit$score-sc)<1e-8,
            max(abs(coef_fit$coef-inv%*%b))<1e-7)
  mass <- sum(vapply(seq_len(m),function(j)
    integrate(function(z)sobolev_density(coef_fit,z),t[j],t[j+1],
              rel.tol=1e-7,abs.tol=1e-9)$value,0))
  stopifnot(abs(mass-1)<1e-5)
}
for(k in c(1,3,5)){
  fit <- sobolev_orders(x,max_order=k)
  stopifnot(fit$selection$score==min(fit$selection$candidates$score),
            all(sobolev_density(fit,seq(0,1,length.out=500))>=0))
}
cat("Order selection, dense comparison through order six and mass checks passed.\n")
