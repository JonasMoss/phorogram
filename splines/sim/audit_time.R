source("sim/audit_lib.R")
source("sim/fancy_affine.R")
if(requireNamespace("histogram",quietly=TRUE)){
  histogram <- histogram::histogram
}else{
  for(f in list.files("../.lake/histogram/R","[.]R$",full.names=TRUE))source(f)
}
stopifnot(is.function(histogram))
set.seed(8319)
result <- list()
for(n in c(500,10000,100000)){
  u <- rbeta(n,3,5)
  x <- rnorm(n)
  funcs <- list(FancyUnit=function()bin_scale_hist(u),RegUnit=function()regular_plugin(u),
       FancyReal=function()fancy_unbounded(x),AffineReal=function()fancy_affine(x),
       RegReal=function()regular_unbounded(x),
       WandReal=function(){w<-KernSmooth::dpih(x);b<-sparse_cells(x,w);b$height<-b$count/(n*w);b})
  if(n==500){
    funcs$BRUnit <- function()br_unit(u)
    funcs$RMGReal <- function()histogram(x,plot=FALSE,verbose=FALSE)
  }
  for(key in names(funcs)){
    fit <- funcs[[key]]
    invisible(fit())
    it <- if(key=="RMGReal") 3 else if(key=="BRUnit") 60 else if(n==500) 600 else if(n==10000) 100 else 15
    tm <- replicate(5,system.time(for(j in seq_len(it))fit())[["elapsed"]]*1000/it)
    result[[length(result)+1]] <- data.frame(n=n,method=key,ms=median(tm),lo=min(tm),hi=max(tm),it=it)
  }
}
z <- do.call(rbind,result)
print(z)
write.csv(z,"sim/audit/time.csv",row.names=FALSE)
