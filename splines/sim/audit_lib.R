audit_dir <- if (file.exists("sim/audit_lib.R")) "sim" else "../splines/sim"
source(file.path(audit_dir, "methods.R"))
source(file.path(audit_dir, "balanced.R"))
source(file.path(audit_dir, "boundary.R"))
source(file.path(audit_dir, "regular_plugin.R"))
source(file.path(audit_dir, "regular_unbounded.R"))
source(file.path(audit_dir, "fancy_unbounded.R"))
source(file.path(audit_dir, "kogure.R"))

# Two-component Gaussian mixtures with analytic squared norm.
gauss_mix <- function(p,mu,s){
 list(draw=function(n){i<-sample.int(length(p),n,TRUE,p); rnorm(n,mu[i],s[i])},
      cdf=function(x) Reduce("+",lapply(seq_along(mu),function(i) p[i]*pnorm(x,mu[i],s[i]))),
      norm2=sum(outer(seq_along(p),seq_along(p),function(i,j)
        p[i]*p[j]*dnorm(mu[i],mu[j],sqrt(s[i]^2+s[j]^2)))))
}
gamma_law <- function(a){
 list(draw=function(n) rgamma(n,a),cdf=function(x) pgamma(x,a),
      norm2=exp(lgamma(2*a-1)-2*lgamma(a)-(2*a-1)*log(2)))
}
cos_law <- function(k,A){
 list(draw=function(n){
  x <- numeric()
  while(length(x)<n){
   u <- runif(2*n)
   x <- c(x,u[runif(2*n)*(1+A)<1+A*cos(2*pi*k*u)])
  }
  x[1:n]
 },cdf=function(x) x+A*sin(2*pi*k*x)/(2*pi*k),norm2=1+A^2/2)
}
catalog <- list(
 unit=list(Gentle=cos_law(1,.15),Waves=cos_law(4,.7),Ramp=beta_law(1,4),
           Bowl=beta_law(c(1,6),c(6,1),c(.3,.7)),
           Peak=beta_law(c(2,85),c(3,30),c(.8,.2)),
           Modes=beta_law(c(15,36,60),c(55,36,10),c(.2,.5,.3))),
 positive=list(Gamma2=gamma_law(2),Gamma5=gamma_law(5),Gamma100=gamma_law(100),
               HalfNormal=list(draw=function(n)abs(rnorm(n)),cdf=function(x)2*pnorm(x)-1,norm2=1/sqrt(pi)),
               Lognormal=list(draw=function(n)rlnorm(n),cdf=plnorm,norm2=exp(.25)/(2*sqrt(pi))),
               Lomax=list(draw=function(n)runif(n)^(-.5)-1,cdf=function(x)1-(1+x)^(-2),norm2=4/5)),
 real=list(Student3=list(draw=function(n)rt(n,3),cdf=function(x)pt(x,3),norm2=integrate(function(x)dt(x,3)^2,-Inf,Inf,rel.tol=1e-12)$value),
           Logistic=list(draw=rlogis,cdf=plogis,norm2=1/6),
           Separated=gauss_mix(c(.5,.5),c(-3,3),c(.6,.6)),
           Shoulder=gauss_mix(c(.7,.3),c(0,1.5),c(1,.45)),
           Spike=gauss_mix(c(.85,.15),c(0,0),c(1,.08)),
           Outliers=gauss_mix(c(.9,.1),c(0,0),c(1,8))))
# Exact total ISE via the CDF. Sparse formats can omit empty cells.
loss <- function(law,l,w,y){
 stopifnot(all(w>0),all(y>=0),abs(sum(y*w)-1)<1e-7)
 p <- law$cdf(l+w)-law$cdf(l)
 v <- law$norm2+sum(y*(w*y-2*p))
 stopifnot(is.finite(v),v>=-1e-8)
 max(0,v)
}
fancy_loss <- function(f,law){
 j <- f$tail_index
 l <- f$center+f$unit*(ifelse(j<0,f$lo,f$hi)+j/f$r)
 loss(law,c(head(f$breaks,-1),l),c(diff(f$breaks),rep(f$unit/f$r,length(j))),c(f$y,f$tail_y))
}
reg_loss <- function(f,law)loss(law,f$index*f$width,f$width,f$height)
br_unit <- function(x) {
 n <- length(x)
 scores <- vapply(seq_len(min(1000,floor(n/log(n)))),function(j){
    a <- tabulate(1L+pmin(j-1L,floor(j*x)),j)
    a <- a[a>0]
    j+log(j)^2.5-sum(a*log(a*j/n))
 },0)
 hist_fit(x,grid(which.min(scores)))
}
audit_one <- function(x,law,s,with_rmg=TRUE){
 n <- length(x)
 w <- KernSmooth::dpih(x)
 stopifnot(is.finite(w),w>0)
 if(s=="unit"){
   h <- bin_scale_hist(x)
   reg <- regular_plugin(x)
   ise <- function(f)hist_ise(f,law)
   a <- c(Fancy=ise(h),Reg=ise(reg),Wand=ise(hist_fit(x,grid(max(1,round(1/w))))),
          BR=ise(br_unit(x)),K11=ise(kogure_hist(x)),Matched=ise(hist_fit(x,grid(length(h$y)))),
          NoEdge=ise(balanced_hist(x,TRUE,FALSE,TRUE,n^(-1/6))),outside=0)
 }else{
   f <- fancy_unbounded(x,s)
   b <- sparse_cells(x,w)
   b$width <- w
   b$height <- b$count/(n*w)
   a <- c(Fancy=fancy_loss(f,law),Reg=reg_loss(regular_unbounded(x,s),law),Wand=reg_loss(b,law),
          BR=NA,K11=NA,Matched=NA,NoEdge=NA,outside=sum(f$tail_y)*f$unit/f$r)
 }
 # Original package support = sample range for all domains.
 rmg <- irregular <- NA_real_
 if(with_rmg){
   h <- histogram(x,verbose=FALSE,plot=FALSE)
   rmg <- loss(law,head(h$breaks,-1),diff(h$breaks),h$density)
   irregular <- as.numeric(!h$equidist)
 }
 c(a,RMG=rmg,irregular=irregular)
}
audit_cell <- function(i,reps=120){
 s <- names(catalog)[1+(i-1)%/%24]
 k <- 1+((i-1)%/%4)%%6
 law <- catalog[[s]][[k]]
 n <- c(100,500,2000,10000)[1+(i-1)%%4]
 set.seed(572341+i)
 a <- replicate(reps,audit_one(law$draw(n),law,s,n<=2000))
 data.frame(s=s,id=names(catalog[[s]])[k],n=n,rep=seq_len(reps),t(a))
}
