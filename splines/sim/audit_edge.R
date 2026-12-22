source("sim/audit_lib.R")
targets <- list(Uniform=beta_law(1,1),Linear=beta_law(2,1),
    JH13=beta_law(c(2,10),c(20,2),c(.7,.3)),Ramp=catalog$unit$Ramp)
set.seed(62031)
rows <- list()
for(id in names(targets))for(n in c(100,500,2000,10000)){
 law <- targets[[id]]
 a <- replicate(300,{
   x <- law$draw(n)
   base <- balanced_hist(x,TRUE,FALSE,TRUE,n^(-1/6))
   fit <- boundary_hist(x,base,full=TRUE)
   c(full=hist_ise(fit,law),plain=hist_ise(base,law),changed=!identical(base$t,fit$t),
     bins=length(fit$y),one=length(fit$y)==1)
 })
 delta <- a[1,]-a[2,]
 rows[[length(rows)+1]] <- data.frame(id=id,n=n,t(rowMeans(a)),gap=mean(delta),
    se=sd(delta)/sqrt(ncol(a)),ratio=mean(a[1,])/mean(a[2,]))
}
tab <- do.call(rbind,rows)
print(tab,digits=3)
write.csv(tab,"sim/audit/edge.csv",row.names=FALSE)
