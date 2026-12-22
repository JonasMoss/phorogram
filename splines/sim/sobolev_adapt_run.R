# Paired finite-sample sensitivity, not an estimate of a minimax exponent.
source("sim/methods.R")
source("sim/spline_knots.R")
source("sim/sobolev_select.R")
source("sim/sobolev_adapt.R")
source("sim/sobolev_orders.R")
quad <- order_gauss(16)
integrated_loss <- function(fit,law,id){
  # Split at the jump and all polynomial crossings. On the pole's
  # first cell x=h*u^4 removes the singularity from the cross term.
  t <- sort(unique(c(fit$t,.37)))
  h <- diff(t)
  x <- t[-length(t)]+outer(h,quad$z)
  w <- outer(h,quad$w)
  if(id=="Pole"){
    x[1,] <- h[1]*quad$z^4
    w[1,] <- 4*h[1]*quad$w*quad$z^3
  }
  y <- sobolev_density(fit,as.vector(x))
  law$norm2+sum(as.vector(w)*y*(y-2*law$pdf(as.vector(x))))
}
targets <- list(Uniform=beta_law(1,1),Bump=beta_law(c(1,2),c(1,2),c(.5,.5)),
                Twins=laws$Twins,Jump=step_law(c(0,.37,1),c(.8,.2)),
                Pole=beta_law(.75,1))
n <- 1024L
set.seed(72403)
runs <- do.call(rbind,lapply(names(targets),function(id){
  law <- targets[[id]]
  result <- t(replicate(200,{
    x <- law$draw(n)
    fit <- sobolev_adapt(x,"linear")
    auto <- sobolev_orders(x)
    stopifnot(max(auto$selection$candidates$order)==3,
              abs(integrated_loss(fit,law,id)-linear_ise(fit,law))<1e-7)
    block <- fit$selection$block
    switched <- fit$selection$source=="dyadic"
    original <- if(switched)spline_fit(x,"linear",knots=sobolev_grid(block$counts)) else fit
    c(blockISE=linear_ise(original,law),adaptiveISE=linear_ise(fit,law),
      orderISE=integrated_loss(auto,law,id),blockM=sum(block$counts),
      adaptiveM=length(fit$raw_t)-1L,switchRate=as.numeric(switched),
      order=auto$selection$order,cells=auto$selection$cells)
  }))
  data.frame(target=id,draw=seq_len(nrow(result)),result)
}))
write.csv(runs,"sim/sobolev_adapt_runs.csv",row.names=FALSE)
summary_table <- do.call(rbind,lapply(split(runs,runs$target),function(d){
  ratio <- mean(d$adaptiveISE)/mean(d$blockISE)
  se <- sd(d$adaptiveISE/mean(d$adaptiveISE)-d$blockISE/mean(d$blockISE))/sqrt(nrow(d))
  c(colMeans(d[3:8]),ratio=ratio,lo=ratio*exp(-1.96*se),hi=ratio*exp(1.96*se))
}))
print(round(summary_table,5))
print(table(runs$target,runs$order))
