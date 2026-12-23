# Run from splines with the same RESEARCH_DIR as paired.R
source("sim/jh_laws.R")
dyn.load(commandArgs(TRUE)[1])
old <- read.csv("../oracle/sim/jh/runs.csv")
one <- function(k) {
  law <- law_jh(k)
  do.call(rbind,lapply(unique(old$n),function(n){
    z <- old[old$id==k & old$n==n,]
    set.seed(309827+100000*k+n)
    g <- as.integer(z$G[1])
    F <- law$cdf(grid(g))
    freq <- function(x) as.integer(c(0,cumsum(tabulate(1L+floor(g*x),g))))
    a <- t(vapply(z$rep,function(i){
      x <- law$draw(n)
      .C("audit",g,freq(head(x,n-ceiling(n^(5/6)))),freq(x),F,law$norm2,out=double(7))$out
    },numeric(7)))
    colnames(a) <- c("replay","pinned","population","refit","blocks","err","hindsight")
    stopifnot(max(abs(z$selected-a[,1]))<1e-9,max(a[,6])<1e-10,
              all(z$oracle<=a[,2]+1e-9),all(a[,2]<=apply(a[,c(1,3,4)],1,min)+1e-9))
    cbind(z[,c("id","n","rep","oracle","cv","selected")],a)
  }))
}
d <- do.call(rbind,lapply(ids,one))
print(max(d$err))
s <- aggregate(.~id+n,subset(d,select=-rep),mean)
s$reps <- 100L
write.csv(s,"../oracle/sim/jh/audit.csv",row.names=FALSE)
for(n in unique(d$n)){
  b <- s[s$n==n,]
  print(n)
  print(round(apply(b[,c("pinned","population","refit","selected","hindsight","cv")]/b$oracle,2,median),3))
}
