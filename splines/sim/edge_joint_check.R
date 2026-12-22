source("sim/edge_joint_study.R")
# Independently evaluate weighted linear and log-spline fits. Splitting
# at each knot keeps numerical integration away from derivative jumps.
set.seed(17471)
for(k in c(1,3,4,7,8)){
  x <- edge_laws[[k]]$draw(1000)
  m <- 4
  rule <- ep_rule(m)
  joint <- ep_global(x,m)
  finer <- ep_global(x,m,rule=ep_rule(m,72))
  stopifnot(max(abs(finer$co-joint$co),abs(finer$power-joint$power))<1e-5)
  weighted <- ep_weighted(x,joint$power,m)
  for(f in list(joint,weighted)){
    mass <- sum(vapply(1:m,function(j)
      integrate(function(u)ep_density(f,u),(j-1)/m,j/m,rel.tol=1e-8)$value,0))
    stopifnot(abs(mass-1)<1e-6,f$power>=-.49,all(ep_density(f,x)>=0))
  }
  # Verify the convex optimum by a different optimizer.
  target <- (length(x)*ep_stats(x,m)$stat+c(-1,-1,rep(1/m,m-1),.5/m))/(length(x)+1)
  fun <- function(theta)log(sum(rule$w*exp(drop(rule$X%*%theta))))-sum(target*theta)
  other <- optim(rep(0,m+2),fun,method="L-BFGS-B",lower=c(-.49,-.49,rep(-Inf,m)),
                 upper=c(4,4,rep(Inf,m)),control=list(factr=1e4))
  th <- c(joint$power,joint$co[-1]-joint$co[1])
  stopifnot(abs(other$value-fun(th))<1e-6,joint$kkt<1e-6)
}
# Check squared pole integrals close to the lower endpoint bound.
law <- edge_laws$Uniform
for(a in c(-.49,-.45,-.15)){
  f <- list(power=c(a,0),co=rep(1+a,5),m=4,logfit=FALSE)
  stopifnot(abs(edge_loss(f,law,ep_rule(4)) - ((1+a)^2/(1+2*a)-1))<1e-9)
}
# A pure-power sample of deterministic quantiles tests the local objective.
x <- (((1:10000)-.5)/10000)^(1/.7)
out <- ep_local_side(x,1,c(-.49,4))
stopifnot(abs(out[1]+.3)<.005)
cat("Mass, near-pole loss, global optimization, quadrature and local power checks passed.\n")
