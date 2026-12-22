source("sim/bd/study.R")
src <- file.path(Sys.getenv("USERPROFILE"),"Documents/research/nonparametrics/semigroup-kde/code/r-package/R/berlinet_devroye.R")
if(length(commandArgs(TRUE)))src <- commandArgs(TRUE)[1]
catalog <- subset(read.csv("sim/whole/benchmarks.csv"),set=="bd" & entire_line & L2)
stopifnot(identical(as.numeric(catalog$position),bd_ids))
source(src)
for(i in bd_ids){
 f <- bd_law(i)
 x <- sort(unique(c(seq(-30,30,by=.01),-1e4,1e4)))
 stopifnot(abs(catalog$norm2[catalog$position==i]-f$norm2)<1e-12,
   max(abs(f$d(x)-bd_density(x,i)))<1e-11,all(diff(f$cdf(x))>=-1e-14))
 cuts <- c(-Inf,-21,-20,-19,-4,-2,-1,0,1,2,2.8,2.9,3,4,10,Inf)
 p <- sapply(seq_len(length(cuts)-1),function(j)
              integrate(f$d,cuts[j],cuts[j+1],rel.tol=1e-10,abs.tol=1e-11,subdivisions=500)$value)
 print(c(i,max(abs(p-diff(f$cdf(cuts))))));stopifnot(max(abs(p-diff(f$cdf(cuts))))<1e-8)
 set.seed(8456+i)
 x <- f$draw(1e5)
 U <- sort(f$cdf(x))
 stopifnot(max(abs(U-seq_along(U)/length(U)))<.012)
}
print("Densities, norms, CDFs and generators checked")
