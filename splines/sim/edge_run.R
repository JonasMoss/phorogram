source("sim/jh_laws.R")
source("sim/boundary.R")
fresh <- "--fresh" %in% commandArgs(TRUE); tag <- if(fresh) "_fresh" else ""; saved <- read.csv("sim/jh/runs.csv")
stopifnot(max(abs(edge_inverse(grid(99),1)-grid(99)^1.5))<1e-12)
for(c in c(-1,-.7,.3,1)){
 p <- grid(100)
 u <- edge_inverse(p,c)
 stopifnot(max(abs(((1-c+2*c*u)^(2/3)-(1-c)^(2/3))/((1+c)^(2/3)-(1-c)^(2/3))-p))<1e-8)
}
rows <- list()
for(k in ids){
 law <- law_jh(k)
 for(n in unique(saved$n)){
  orig <- saved[saved$id==k & saved$n==n,]
  set.seed((if(fresh) 738294 else 572913)+100000*k+n)
  a <- replicate(200,{
   x <- law$draw(n)
   b <- balanced_hist(x,TRUE)
   e <- boundary_hist(x,b)
   fixed <- boundary_hist(x,b,TRUE)
   stopifnot(all(diff(e$t)>0),abs(sum(diff(e$t)*e$y)-1)<1e-9,length(fixed$y)==length(b$y))
   c(br=if(fresh) hist_ise(select_models(x)$br,law) else NA,old=hist_ise(b,law),edge=hist_ise(e,law),fixed=hist_ise(fixed,law),
     bins=length(e$y),changed=!is.null(e$contrast),first=b$t[2],newfirst=e$t[2])
  })
  if(!fresh){stopifnot(max(abs(a["old",]-orig$Ours))<1e-9); a["br",] <- orig$BR}
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,rep=1:200,t(a))
 }
}
x <- do.call(rbind,rows)
write.csv(x,paste0("sim/jh/edge_runs",tag,".csv"),row.names=FALSE)
s <- do.call(rbind,lapply(split(x,list(x$id,x$n)),function(z){
 d <- z$edge-z$old
 data.frame(id=z$id[1],n=z$n[1],old=mean(z$old),edge=mean(z$edge),fixed=mean(z$fixed),br=mean(z$br),
   change=100*mean(d)/mean(z$old),se=sd(d)/sqrt(nrow(z)),bins=median(z$bins),active=mean(z$changed),
   first=median(z$first),newfirst=median(z$newfirst))
}))
write.csv(s,paste0("sim/jh/edge",tag,".csv"),row.names=FALSE)
print(round(matrix(s$change,12),1));print(subset(s,id==13),digits=4)
print(table(s$n,s$edge<s$br))

