# From splines/, same RESEARCH_DIR as paired.R
source("sim/jh_laws.R")
dyn.load(commandArgs(TRUE)[1])
prefix <- function(x,g) as.integer(c(0,cumsum(tabulate(x,g))))
path <- "../oracle/sim/jh/"
old <- read.csv(paste0(path,"runs.csv"))
one <- function(id) {
  law <- law_jh(id)
  do.call(rbind,lapply(unique(old$n),function(n){
    d <- old[old$id==id & old$n==n,]
    set.seed(309827+100000*id+n)
    g <- as.integer(d$G[1])
    F <- law$cdf(grid(g))
    a <- t(vapply(d$rep,function(i){
      x <- law$draw(n)
      .C("trial_intrinsic",g,prefix(1L+floor(x*g),g),F,law$norm2,out=double(6))$out
    },numeric(6)))
    stopifnot(max(abs(a[,1]-d$oracle))<1e-9,all(a[,c(2,3)]>=d$oracle-1e-10))
    colnames(a) <- c("check","intrinsic","unprotected","k","s","bins")
    cbind(d[,c("id","n","rep","oracle","selected","cv")],a[,-1])
  }))
}
d <- do.call(rbind,lapply(ids,one))
for(key in c("intrinsic","unprotected")){
  d[[paste0(key,"_minus_cv")]] <- d[[key]]-d$cv
  d[[paste0(key,"_minus_old")]] <- d[[key]]-d$selected
}
s <- aggregate(.~id+n,subset(d,select=-rep),mean)
se <- aggregate(.~id+n,d[,c("id","n",grep("_minus_",names(d),value=TRUE))],function(x)sd(x)/sqrt(length(x)))
s <- merge(s,se,by=c("id","n"),suffixes=c("","_se"))
write.csv(s,paste0(path,"intrinsic.csv"),row.names=FALSE)
for(n in unique(s$n)){
  b <- s[s$n==n,]
  print(n)
  print(round(apply(b[,c("selected","intrinsic","unprotected","cv")]/b$oracle,2,median),3))
}
print(colSums(s[,grep("_minus_.*(?<!_se)$",names(s),perl=TRUE)]<0))
