# Separate exploratory check with settings absent from the pilot audit.
source("sim/audit_lib.R")
source("sim/fancy_affine.R")
source("sim/quarter_hist.R")
dir.create("sim/quarter",showWarnings=FALSE)
source("sim/quarter_laws.R")
a <- list()
for(k in seq_along(newlaws))for(n in c(200,1000,5000)){
  law <- newlaws[[k]]
  set.seed(20261+10000*k+n)
  z <- replicate(200,{
    x <- law$draw(n)
    h <- quarter_hist(x,"real",rule="binomial")
    f <- fancy_affine(x,"real")
    u <- quarter_hist(x,"real","global",rule="binomial")
    w <- KernSmooth::dpih(x)
    b <- sparse_cells(x,w)
    b$width <- w
    b$height <- b$count/(n*w)
    c(Base=fancy_loss(f,law),Local=fancy_loss(h,law),Global=fancy_loss(u,law),
      Wand=reg_loss(b,law),hit=any(h$multiplier>1))
  })
  m <- rowMeans(z)
  a[[length(a)+1]] <- data.frame(id=names(newlaws)[k],n=n,t(m),
     ratio=m[2]/m[1],global=m[3]/m[1],vsWand=m[2]/m[4],
     gap=m[2]-m[1],se=sd(z[2,]-z[1,])/sqrt(ncol(z)))
}
a <- do.call(rbind,a)
print(a,digits=3,row.names=FALSE)
print(aggregate(cbind(ratio,global,vsWand)~id,a,function(x)exp(mean(log(x)))))
write.csv(a,"sim/quarter/check.csv",row.names=FALSE)
