# Audit large losses against the full package and the actual fitted bins.
source("sim/bd/study.R")
check_rmg <- function(d){
  cases <- do.call(rbind,lapply(split(d,list(d$id,d$n)),function(g){
    g[c(which.max(g$RMG),which.min(abs(g$RMG-median(g$RMG)))),]
  }))
  audit <- do.call(rbind,lapply(seq_len(nrow(cases)),function(i){
    row <- cases[i,]
    set.seed(row$seed)
    law <- bd_law(row$id)
    x <- law$draw(row$n)
    h <- histogram(x,verbose=FALSE,plot=FALSE)
    w <- diff(h$breaks)
    j <- which.max(w*h$density^2)
    ise <- law$norm2+sum(w*h$density^2-2*h$density*diff(law$cdf(h$breaks)))
    stopifnot(abs(sum(w*h$density)-1)<1e-7)
    data.frame(row[c("id","n","rep","seed","RMG")],package=ise,
        width=w[j],count=round(w[j]*h$density[j]*row$n),height=h$density[j],
        rel_diff=abs(ise-row$RMG)/max(1e-8,row$RMG))
  }))
  print(head(audit[order(-audit$RMG),],6),digits=5)
  print(subset(audit,rel_diff>1e-6))
  audit
}
if(sys.nframe()==0){
  d <- read.csv("sim/bd/small-runs.csv")
  audit <- check_rmg(d)
  write.csv(audit,"sim/bd/small-audit.csv",row.names=FALSE)
  print(aggregate(wand_warn~id,d,sum))
  print(with(d,tapply(SJ<RMG,n,mean)))
  print(with(d,tapply(RMG,list(id,n),function(v)max(v)/sum(v))),digits=2)
}
