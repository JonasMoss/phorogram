# Paired replication of quarter_run.R and quarter_check.R, with new cutoffs.
source("sim/audit_lib.R")
source("sim/fancy_affine.R")
source("sim/quarter_hist.R")
source("sim/quarter_laws.R")
folder <- "sim/quarter"
audit <- read.csv(file.path(folder,"runs.csv"))
waves <- read.csv(file.path(folder,"wave_runs.csv"))
extra <- read.csv(file.path(folder,"check.csv"))
run_case <- function(law,s,id,n,reps,seed,group){
  set.seed(seed)
  lossfun <- if(s=="unit")hist_ise else fancy_loss
  value <- function(f){
    w <- diff(f$breaks)
    stopifnot(all(w>0),abs(sum(f$y*w)+sum(f$tail_y)*f$unit/f$r-1)<1e-8)
    lossfun(f,law)
  }
  global <- function(x,f,rule){
    if(min(f$multiplier)==max(f$multiplier))return(f)
    quarter_hist(x,s,"global",rule=rule)
  }
  z <- replicate(reps,{
    x <- law$draw(n)
    b <- quarter_hist(x,s,rule="binomial")
    a <- quarter_hist(x,s,rule="risk")
    e <- quarter_hist(x,s,rule="risk_finite")
    stopifnot(all(e$multiplier>=a$multiplier))
    ag <- global(x,a,"risk")
    bg <- global(x,b,"binomial")
    c(Binom=value(b),Risk=value(a),Finite=value(e),BinomGlobal=value(bg),RiskGlobal=value(ag),
      changed=any(e$multiplier!=a$multiplier),
      oldAny=any(b$multiplier>1),newAny=any(a$multiplier>1),
      oldFrac=mean(b$multiplier>1),newFrac=mean(a$multiplier>1),
      oldTop=mean(b$multiplier==8),newTop=mean(a$multiplier==8),
      oldHits=sum(b$hits),newHits=sum(a$hits),
      oldBins=length(b$y),newBins=length(a$y))
  })
  d <- data.frame(group=group,s=s,id=id,n=n,rep=seq_len(reps),t(z))
  old <- switch(group,audit=audit,waves=waves,extra=extra)
  prev <- old[old$id==id & old$n==n,]
  same <- function(x,y)stopifnot(length(x)==length(y),max(abs(x-y))<1e-9)
  if(group=="extra"){
    stopifnot(nrow(prev)==1)
    same(c(mean(d$Binom),mean(d$BinomGlobal),mean(d$oldAny)),unlist(prev[c("Local","Global","hit")]))
  }else{
    same(d$rep,prev$rep)
    same(d$Binom,prev$Local)
    same(d$BinomGlobal,prev$Global)
    same(d$oldFrac,prev$fraction)
    same(d$oldBins,prev$bins)
  }
  d
}
rows <- list()
for(i in 1:72){
  s <- names(catalog)[1+(i-1)%/%24]
  k <- 1+((i-1)%/%4)%%6
  n <- c(100,500,2000,10000)[1+(i-1)%%4]
  rows[[i]] <- run_case(catalog[[s]][[k]],s,names(catalog[[s]])[k],n,120,572341+i,"audit")
}
cat("Matched the original audit\n")
for(k in c(0,1,4,9,10,11,19,20,21)){
  law <- if(k==0)beta_law(1,1) else cos_law(k,.8)
  rows[[length(rows)+1]] <- run_case(law,"unit",paste0("cos",k),3125,200,551212+k,"waves")
}
cat("Matched the original oscillation checks\n")
for(k in seq_along(newlaws))for(n in c(200,1000,5000)){
  rows[[length(rows)+1]] <- run_case(newlaws[[k]],"real",names(newlaws)[k],n,200,20261+10000*k+n,"extra")
}
cat("Matched the original mixture summaries\n")
d <- do.call(rbind,rows)
stopifnot(nrow(d)==14040,all(is.finite(as.matrix(d[,6:ncol(d)]))))
write.csv(d,file.path(folder,"risk_runs.csv"),row.names=FALSE)
