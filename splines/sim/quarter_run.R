source("sim/audit_lib.R")
source("sim/fancy_affine.R")
source("sim/quarter_hist.R")
dir.create("sim/quarter",showWarnings=FALSE)
check_case <- function(law,s,id,n,reps,seed){
  set.seed(seed)
  bounded <- s=="unit"
  lossfun <- if(bounded) hist_ise else fancy_loss
  a <- replicate(reps,{
    x <- law$draw(n)
    base <- if(bounded)bin_scale_hist(x) else fancy_affine(x,s)
    local <- quarter_hist(x,s,rule="binomial")
    mult <- local$multiplier
    global <- if(min(mult)==max(mult))local else quarter_hist(x,s,"global",rule="binomial")
    f <- if(max(mult)==1)local else quarter_hist(x,s,"fixed")
    stopifnot(max(abs(f$breaks-(if(bounded)base$t else base$breaks)))<1e-8,
              abs(lossfun(f,law)-lossfun(base,law))<1e-8,
              abs(sum(local$y*diff(local$breaks))+sum(local$tail_y)*local$unit/local$r-1)<1e-8)
    c(Base=lossfun(base,law),Local=lossfun(local,law),Global=lossfun(global,law),
      active=any(mult>1),fraction=mean(mult>1),maxlev=max(mult),bins=length(local$y))
  })
  data.frame(s=s,id=id,n=n,rep=seq_len(reps),t(a))
}
summarize <- function(d){
  do.call(rbind,lapply(split(d,list(d$id,d$n),drop=TRUE),function(z){
    a <- z$Local-z$Base
    data.frame(z[1,1:3],reps=nrow(z),base=mean(z$Base),local=mean(z$Local),
      ratio=mean(z$Local)/mean(z$Base),global=mean(z$Global)/mean(z$Base),
      gap=mean(a),se=sd(a)/sqrt(nrow(z)),active=mean(z$active),fraction=mean(z$fraction),
      top=mean(z$maxlev),bins=mean(z$bins))
  }))
}
suite <- list()
for(i in 1:72){
  s <- names(catalog)[1+(i-1)%/%24]
  k <- 1+((i-1)%/%4)%%6
  n <- c(100,500,2000,10000)[1+(i-1)%%4]
  suite[[i]] <- check_case(catalog[[s]][[k]],s,names(catalog[[s]])[k],n,120,572341+i)
}
d <- do.call(rbind,suite)
old <- read.csv("sim/audit/runs.csv")
aff <- read.csv("sim/audit/affine.csv")
stopifnot(all(d$id==old$id & d$n==old$n),max(abs((d$Base-old$Fancy)[d$s=="unit"]))<1e-9)
for(j in seq_len(nrow(aff)))stopifnot(abs(mean(d$Base[d$id==aff$id[j] & d$n==aff$n[j]])-aff$affine[j])<1e-9)
d$Wand <- old$Wand
d$Reg <- old$Reg
write.csv(d,"sim/quarter/runs.csv",row.names=FALSE)
tab <- summarize(d)
write.csv(tab,"sim/quarter/summary.csv",row.names=FALSE)
print(aggregate(cbind(ratio,global)~s,tab,function(x)exp(mean(log(x)))))
print(subset(tab,n==2000 | ratio>1.1),digits=3)
w <- do.call(rbind,lapply(c(0,1,4,9,10,11,19,20,21),function(k){
  law <- if(k==0)beta_law(1,1) else cos_law(k,.8)
  check_case(law,"unit",paste0("cos",k),3125,200,551212+k)
}))
write.csv(w,"sim/quarter/wave_runs.csv",row.names=FALSE)
print(summarize(w),digits=3)
write.csv(summarize(w),"sim/quarter/waves.csv",row.names=FALSE)
