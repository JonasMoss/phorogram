# From splines/, same RESEARCH_DIR as paired.R
source("sim/jh_laws.R")
dyn.load(commandArgs(TRUE)[1])
# Compare shortcut against literal leave-one-out refits, including ties.
x <- c(1L,1L,2L,4L,4L,5L,8L,10L,11L,16L)
prefix <- function(x,g) as.integer(c(0,cumsum(tabulate(x,g))))
for(k in c(1L,2L,4L,8L)) for(method in 0:1){
  pilot <- function(x){
    q <- 16/k
    Z <- (seq_len(q)-.5)/q-.5
    r <- if(method==0) 4*sign(Z) else Z/mean(Z^2)
    M <- matrix(tabulate(x,16),q)
    as.vector(k*(rep(colSums(M),each=q)+outer(Z,drop(r%*%M)))/length(x))
  }
  direct <- mean(pilot(x)^2)-2*mean(sapply(seq_along(x),function(i)pilot(x[-i])[x[i]]))
  fast <- .C("checkcv",16L,prefix(x,16),k,method,a=double(1))$a
  stopifnot(abs(direct-fast)<1e-11)
}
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
      .C("variants",g,prefix(1L+floor(x*g),g),F,law$norm2,out=double(7))$out
    },numeric(7)))
    stopifnot(max(abs(a[,1]-d$oracle))<1e-9,all(a[,c(2,3,5,6)]>=d$oracle-1e-10))
    colnames(a) <- c("check","half_pinned","half","half_k","ls_pinned","ls","ls_k")
    cbind(d[,c("id","n","rep","oracle","selected","cv")],a[,-1])
  }))
}
d <- do.call(rbind,lapply(ids,one))
for(key in c("half","ls")){
  d[[paste0(key,"_minus_cv")]] <- d[[key]]-d$cv
  d[[paste0(key,"_minus_old")]] <- d[[key]]-d$selected
}
s <- aggregate(.~id+n,subset(d,select=-rep),mean)
se <- aggregate(.~id+n,d[,c("id","n",grep("_minus_",names(d),value=TRUE))],function(x)sd(x)/sqrt(length(x)))
s <- merge(s,se,by=c("id","n"),suffixes=c("","_se"))
write.csv(s,paste0(path,"variants.csv"),row.names=FALSE)
for(n in unique(s$n)){
  b <- s[s$n==n,]
  print(n)
  print(round(apply(b[,c("selected","half_pinned","half","ls_pinned","ls","cv")]/b$oracle,2,median),3))
}
print(colSums(s[,grep("_minus_.*(?<!_se)$",names(s),perl=TRUE)]<0))
