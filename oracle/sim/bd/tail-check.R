# Paired sensitivity analysis only. Change exterior bins without changing
# the projection, bandwidth, core endpoints or published benchmark files.
source("../splines/sim/audit_lib.R")
source("sim/whole/hist.R")
source("sim/bd/laws.R")
d <- read.csv("sim/bd/small-runs.csv")
check_tail <- function(rows){
  id <- rows$id[1]
  n <- rows$n[1]
  law <- bd_law(id)
  h <- n^(-1/3)
  M <- ceiling(2*n^(1/12))
  # On each side, group the old cells in runs of 1, 2, 4, 8, 8, ...
  # For the left tail reflect the integer cell index, not the data,
  # to preserve the original half-open endpoint convention.
  delta <- vapply(seq_len(nrow(rows)),function(i){
    set.seed(rows$seed[i])
    x <- law$draw(n)
    v <- x[x < -M | x >= M]
    stopifnot(abs(length(v)/n-rows$outside[i])<1e-12)
    if(!length(v))return(0)
    j <- floor((v-sign(v)*M)/h)
    stopifnot(all(abs(j)<2^52))
    u <- ifelse(j<0,-j-1,j)
    w <- ifelse(u<1,1,ifelse(u<3,2,ifelse(u<7,4,8)))
    a <- w*floor((u+1)/w)-1
    first <- ifelse(j<0,-a-w,a)
    stopifnot(all(first<=j & j<first+w))
    charge <- function(start,width){
      keep <- !duplicated(start)
      p <- tabulate(match(start,start[keep]),sum(keep))/n
      left <- sign(start[keep]+.5)*M+start[keep]*h
      len <- width[keep]*h
      sum(p/len*(p-2*(law$cdf(left+len)-law$cdf(left))))
    }
    charge(first,w)-charge(j,rep(1,length(j)))
  },0)
  stopifnot(all(rows$oracle+delta>0),all(rows$SJ+delta>0))
  data.frame(id,n,original=mean(rows$SJ),wider=mean(rows$SJ+delta),
             ratio=mean(rows$SJ+delta)/mean(rows$SJ),
             delta=mean(delta),paired_SE=sd(delta)/sqrt(nrow(rows)),
             best_other=min(colMeans(rows[,c("FD","Wand","BR","RMG")])))
}
z <- do.call(rbind,lapply(split(d,list(d$id,d$n)),check_tail))
write.csv(z,"sim/bd/tail-check.csv",row.names=FALSE)
print(subset(z,n==20),digits=4)
print(with(z,tapply(ratio,list(id,n),mean)),digits=4)
print(with(z,tapply(wider<best_other,n,sum)))
