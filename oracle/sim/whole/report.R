source("sim/whole/study.R")
z <- read.csv("sim/whole/runs.csv")
s <- read.csv("sim/whole/sensitivity.csv")
stopifnot(nrow(z)==6600,nrow(s)==990,!anyDuplicated(z$seed),
   all(table(z$id,z$n)==200),all(table(s$id,s$n)==30),
   all(z$oracle<=pmin(z$logref,z$sj,z$fixed)+1e-10))
res <- read.csv("sim/whole/follow.csv")
stopifnot(identical(z$seed,res$seed),all(res$sj_res>=z$oracle-1e-10))
z <- cbind(z,res[,-1])
s <- merge(s,res,by="seed")
stopifnot(all(s$sj_fine>=s$finer-1e-10),all(s$sj_wide>=s$wider-1e-10))
# Density functional via quadrature, splitting at mixture centers.
J <- function(id){
 if(id=="cauchy"){
   f <- function(t) (dcauchy(t)^2*2*abs(t)/(1+t^2))^(2/3)
   return(2*integrate(f,0,Inf,rel.tol=1e-9)$value)
 }
 a <- mw_densities[[id]]
 fun <- function(x){
   f <- df <- 0*x
   for(j in seq_along(a$w)){
    y <- a$w[j]*dnorm(x,a$mu[j],a$sd[j])
    f <- f+y
    df <- df-y*(x-a$mu[j])/a$sd[j]^2
   }
   abs(f*df)^(2/3)
 }
 cuts <- sort(unique(c(-16,a$mu,16)))
 sum(vapply(seq_len(length(cuts)-1),function(i)
    integrate(fun,cuts[i],cuts[i+1],subdivisions=1000L,rel.tol=1e-8)$value,0.))
}
ratio <- function(v,o){
 r <- mean(v)/mean(o)
 c(r,sd(v-r*o)/(sqrt(length(o))*mean(o)))
}
tab <- do.call(rbind,lapply(names(laws),function(id){
 j <- J(id)
 do.call(rbind,lapply(sort(unique(z$n)),function(n){
  a <- z[z$id==id & z$n==n,]
  u <- s[s$id==id & s$n==n,]
  ans <- data.frame(id,label=laws[[id]]$label,n,J=j,oracle=mean(a$oracle),
     oracle_se=sd(a$oracle)/sqrt(nrow(a)),normalized=mean(a$oracle)*n^(2/3)/j,
     tail_pct=100*mean(a$outside),fallback=sum(a$fallback),resolved_fallback=sum(a$res_fallback))
  for(m in c("fixed","logref","sj","sj_res","finer","wider","blocked")){
    d <- if(m %in% names(a))a else u
    ans[[m]] <- mean(d[[m]])
    r <- ratio(d[[m]],d$oracle)
    ans[[paste0(m,"_ratio")]] <- r[1]
    ans[[paste0(m,"_ratio_se")]] <- r[2]
  }
  ans$base_vs_finer <- mean(u$sj_res)/mean(u$finer)
  ans$base_vs_finer_se <- ratio(u$sj_res,u$finer)[2]
  ans$fine_sj_ratio <- mean(u$sj_fine)/mean(u$finer)
  ans$wide_sj_ratio <- mean(u$sj_wide)/mean(u$wider)
  ans
 }))
}))
write.csv(tab,"sim/whole/summary.csv",row.names=FALSE)
print(tab[,c("id","n","logref_ratio","sj_ratio","fixed_ratio","normalized","finer_ratio","wider_ratio","blocked_ratio","fallback")],digits=3)

print(subset(tab,n==65536,select=c(id,sj_res_ratio,sj_res_ratio_se,fine_sj_ratio,wide_sj_ratio)),digits=4)
print(aggregate(cbind(sj_res_ratio,logref_ratio,finer_ratio,blocked_ratio,fine_sj_ratio,base_vs_finer)~n,
                subset(tab,id!="cauchy"),median))
# One compact figure for the paired study
png("sim/whole/risks.png",width=1580,height=1050,res=155)
par(mar=c(0,0,0,0),family="sans",xaxs="i",yaxs="i")
plot.new(); plot.window(c(0,10),c(0,14.7))
ink <- "#152e43"
label <- function(x,y,z,...) text(x,y,z,col=ink,...)
label(.25,14.07,"How close is the honest histogram to the grid oracle?",adj=0,font=2,cex=1.42)
label(.25,13.39,"MISE divided by oracle MISE     /     1.00 = oracle     /     200 paired samples per cell",adj=0,cex=.9)
names <- unique(tab$label)
y <- c(10.55-(0:9)*.86,1.38)
label(.26,11.4,"Density",adj=0,font=2,cex=.9)
label(.26,y,names,adj=0,cex=.9)
segments(.25,2.25,9.75,2.25,col="#b4c4ce")
cols <- colorRampPalette(c("#b2e4d7","#e8f4ef","#fff3da","#fbc598","#ef926b"))(101)
for(j in 1:2){
 center <- 4.32+3.66*(j-1)
 label(center,12.41,c("Log-adjusted reference","Sheather-Jones")[j],font=2,cex=1.05)
 segments(center-1.7,11.94,center+1.7,11.94,col=ink)
 for(k in 1:3){
  xx <- center+(k-2)*1.15
  label(xx,11.4,c("256","4,096","65,536")[k],font=2,cex=.86)
  v <- tab[[c("logref_ratio","sj_res_ratio")[j]]][seq(k,nrow(tab),3)]
  rect(xx-.55,y-.395,xx+.55,y+.395,border=NA,col=cols[1+round(pmin(1,log(v)/log(3))*100)])
  label(xx,y,sprintf("%.2f",v),cex=.88)
 }
}
label(.26,.42,"Both fits use the same sample, candidate knots and tail bins as the oracle. Shading saturates at 3.00.",adj=0,cex=.81)
dev.off()

