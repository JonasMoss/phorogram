source("sim/jh_laws.R")
source("sim/boundary.R")
rows <- list()
for(k in ids){
 law <- law_jh(k)
 t <- grid(2047); P <- diff(law$cdf(t)); M <- diff(law$moment(t))
 for(n in c(50,100,200,500)){
  set.seed(738294+100000*k+n)
  a <- replicate(200,{
   x <- law$draw(n)
   b <- balanced_hist(x,TRUE)
   e <- boundary_hist(x,b)
   u <- boundary_hist(x,balanced_hist(x,TRUE,screen=FALSE))
   z <- select_models(x)
   v <- vapply(list(edge=e,old=b,unscreened=u,br=z$br,cv=z$cv),hist_ise,0,law=law)
   c(v,spline=linear_ise(z$spline,law),kde=linear_ise(cosine_kde(x),law,P,M),
     one=length(e$y)==1,active=!is.null(e$contrast),bins=length(e$y))
  })
  stopifnot(all(is.finite(a)),min(a)>-1e-8)
  rows[[length(rows)+1]] <- data.frame(id=k,n=n,rep=1:200,t(a))
 }
}
x <- do.call(rbind,rows)
write.csv(x,"sim/jh/small_runs.csv",row.names=FALSE)
s <- do.call(rbind,lapply(split(x,list(x$id,x$n)),function(z){
 data.frame(id=z$id[1],n=z$n[1],t(colMeans(z[,4:13])),paired_se=sd(z$edge-z$br)/sqrt(nrow(z)))
}))
write.csv(s,"sim/jh/small.csv",row.names=FALSE)
for(n0 in unique(x$n)){
 z <- subset(s,n==n0)
 print(round(c(n=n0,wins=sum(z$edge<z$br),ratio=median(z$edge/z$br),off=median(z$unscreened/z$br),offwins=sum(z$unscreened<z$br),one=mean(z$one),active=mean(z$active),avg=colMeans(z[,3:9])),4))
}
print(subset(s,id==13),digits=3)
