# Replay all 99 settings of quarter_risk_run.R with the same samples.
source("sim/audit_lib.R")
source("sim/quarter_hist.R")
source("sim/quarter_laws.R")
folder <- "sim/quarter"
old <- read.csv(file.path(folder,"risk_runs.csv"))
run_case <- function(law,s,id,n,reps,seed,group){
  set.seed(seed)
  lossfun <- if(s=="unit")hist_ise else fancy_loss
  z <- replicate(reps,{
    x <- law$draw(n)
    b <- quarter_hist(x,s,rule="binomial")
    h <- quarter_hist(x,s)
    stopifnot(abs(sum(diff(h$breaks)*h$y)+sum(h$tail_y)*h$unit/h$r-1)<1e-8)
    c(prev=lossfun(b,law),Budget=lossfun(h,law),changed=any(b$multiplier!=h$multiplier),
      fraction=mean(h$multiplier>1),hits=sum(h$hits),bins=length(h$y),active=any(h$multiplier>1))
  })
  d <- old[old$group==group & old$id==id & old$n==n,]
  stopifnot(nrow(d)==reps,all(d$rep==seq_len(reps)),all(d$s==s),
            max(abs(d$Binom-z["prev",]))<1e-9,all(is.finite(z)))
  cbind(d[,c("group","s","id","n","rep","Binom","Risk","oldFrac","oldHits","oldBins")],t(z[-1,]))
}
rows <- list()
for(i in 1:72){
  s <- names(catalog)[1+(i-1)%/%24]
  k <- 1+((i-1)%/%4)%%6
  n <- c(100,500,2000,10000)[1+(i-1)%%4]
  rows[[i]] <- run_case(catalog[[s]][[k]],s,names(catalog[[s]])[k],n,120,572341+i,"audit")
}
for(k in c(0,1,4,9,10,11,19,20,21)){
  law <- if(k==0)beta_law(1,1) else cos_law(k,.8)
  rows[[length(rows)+1]] <- run_case(law,"unit",paste0("cos",k),3125,200,551212+k,"waves")
}
for(k in seq_along(newlaws))for(n in c(200,1000,5000)){
  rows[[length(rows)+1]] <- run_case(newlaws[[k]],"real",names(newlaws)[k],n,200,20261+10000*k+n,"extra")
}
d <- do.call(rbind,rows)
stopifnot(nrow(d)==14040)
write.csv(d,file.path(folder,"budget_runs.csv"),row.names=FALSE)
cat("All 14,040 paired samples matched.\n")
