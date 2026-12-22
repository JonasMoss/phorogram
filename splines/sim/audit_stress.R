source("sim/audit_lib.R")
dir.create("sim/audit",showWarnings=FALSE)
set.seed(99028)
# Fixed smooth densities chosen to expose information loss in pilot counts.
n <- 3125
K <- 2*round(2*n^.2)
stopifnot(K==20)
a <- lapply(c(1,4,9,10,11,19,20,21),function(k){
 law <- cos_law(k,.8)
 p <- diff(law$cdf(grid(K)))
 run <- replicate(200,{
  x <- law$draw(n)
  u <- bin_scale_hist(x)
  v <- br_unit(x)
  g <- diff(law$cdf(u$t))
  b <- law$norm2-sum(g^2/diff(u$t))
  c(Fancy=hist_ise(u,law),BR=hist_ise(v,law),Bias2=b,Fbins=length(u$y),BRbins=length(v$y))
 })
 d <- run[1,]-run[2,]
 data.frame(k=k,spread=diff(range(p)),t(rowMeans(run)),diff=mean(d),se=sd(d)/sqrt(length(d)))
})
a <- do.call(rbind,a)
print(a)
write.csv(a,"sim/audit/waves.csv",row.names=FALSE)
# All losses back in original coordinates. Compare identical draws.
set.seed(48291)
n <- 500
scales <- c(1,1.15,1.5,2,1e-6,1e6)
shifts <- c(0,.5,1,2,4,1e5)
tr <- list(Standard=list(draw=rnorm,cdf=pnorm,norm2=1/(2*sqrt(pi))),Separated=catalog$real$Separated)
ans <- list()
for(id in names(tr)){
 law <- tr[[id]]
 dat <- replicate(300,law$draw(n))
 check <- function(a,b){
  g <- list(cdf=function(x)law$cdf((x-b)/a),norm2=law$norm2/a)
  apply(dat,2,function(x){
   z <- a*x+b
   f <- fancy_unbounded(z)
   c(ISE=a*fancy_loss(f,g),outside=sum(f$tail_y)*f$unit/f$r,unit=f$unit/a)
  })
 }
 ref <- check(1,0)
 test <- function(a,b){
  z <- check(a,b)
  d <- z[1,]-ref[1,]
  data.frame(id=id,scale=a,shift=b,t(rowMeans(z)),ratio=mean(z[1,])/mean(ref[1,]),
             gap=mean(d),se=sd(d)/sqrt(length(d)))
 }
 ans[[id]] <- rbind(do.call(rbind,lapply(scales,test,b=0)),do.call(rbind,lapply(shifts[-1],test,a=1)))
}
tab <- do.call(rbind,ans)
print(tab)
write.csv(tab,"sim/audit/units.csv",row.names=FALSE)
# Separate pilot resolution from core coverage using the same s and R.
set.seed(61901)
fine <- fancy_unbounded
formals(fine)$mult <- 1
replace_k <- function(b){
 if(!is.call(b))return(b)
 if(identical(b[[1]],as.name("<-")) && identical(b[[2]],as.name("K")))
    return(quote(K <- 2*max(2,round(mult*2*n^.2))))
 as.call(lapply(b,replace_k))
}
body(fine) <- replace_k(body(fine))
stopifnot(!identical(body(fine),body(fancy_unbounded)))
sel <- list(Separated=catalog$real$Separated,Spike=catalog$real$Spike,Logistic=catalog$real$Logistic,
            Lognormal=catalog$positive$Lognormal,HalfNormal=catalog$positive$HalfNormal)
ans <- list()
for(id in names(sel))for(n in c(100,500,2000,10000)){
 law <- sel[[id]]
 support <- if(id %in% names(catalog$positive)) "positive" else "real"
 runs <- replicate(200,{
  x <- law$draw(n)
  v <- sapply(c(1,2,4),function(mult){
   f <- fine(x,support,mult=mult)
   if(mult==1)stopifnot(identical(f,fancy_unbounded(x,support)))
   fancy_loss(f,law)
  })
  c(v,reg_loss(regular_unbounded(x,support),law))
 })
 row <- rowMeans(runs)
 ans[[length(ans)+1]] <- data.frame(id=id,n=n,base=row[1],twice=row[2]/row[1],four=row[3]/row[1],
    reg=row[4]/row[1],se2=sd(runs[2,]-runs[1,])/sqrt(ncol(runs)),se4=sd(runs[3,]-runs[1,])/sqrt(ncol(runs)))
}
tab <- do.call(rbind,ans)
print(tab)
write.csv(tab,"sim/audit/pilot.csv",row.names=FALSE)
