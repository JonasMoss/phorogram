mode <- match.arg(Sys.getenv("PILOT_MODE","aligned"),c("aligned","sliding"))
prefix <- if(mode=="aligned")"spline" else "sliding"
d <- read.csv(paste0("sim/jh/",prefix,"_runs.csv"))
stopifnot(nrow(d)==19200,all(table(d$id,d$n)==200),all(is.finite(as.matrix(d))))
a <- aggregate(d[,-(1:3)],d[c("id","n")],mean)
write.csv(a,paste0("sim/jh/",prefix,"_means.csv"),row.names=FALSE)
gm <- function(x)exp(mean(log(x)))
fam <- c("histogram","linear","exponential","quadratic")
methods <- c("Reg","BR","banked",fam,"Spline","KDE")
tab <- function(sub){
  sapply(methods,function(j)gm(sub[[j]]/sub$Spline))
}
print(round(rbind(do.call(rbind,lapply(split(a,a$n),tab)),all=tab(a)),3))
# Paired delta-method MC standard errors of geometric mean MISE ratios.
compare <- function(x,y){
  u <- d[[x]]
  v <- d[[y]]
  i <- interaction(d$id,d$n)
  se <- sqrt(sum(tapply(u/ave(u,i)-v/ave(v,i),i,var))/200)/nrow(a)
  r <- a[[x]]/a[[y]]
  c(ratio=gm(r),lo=gm(r)*exp(-1.96*se),hi=gm(r)*exp(1.96*se),
    wins=sum(r<1),min=min(r),max=max(r))
}
for(y in c("Spline","KDE","banked")){
  cat("Relative to",y,"\n")
  print(round(t(sapply(fam,compare,y=y)),3))
}
cat("Adaptive / same count regular in y\n")
print(round(t(sapply(fam,function(j)compare(j,paste0(j,"_reg")))),3))
print(round(do.call(rbind,lapply(split(a,a$id),tab)),2))
print(round(aggregate(a[grep("(_m|_refine)$",names(a))],list(n=a$n),mean),3))
cat("Influence of individual densities on placement gains and comparison with spline CV\n")
print(round(t(sapply(fam,function(j){
  risk <- a[[j]]
  reg <- a[[paste0(j,"_reg")]]
  r <- risk/reg
  bylaw <- tapply(r,a$id,gm)
  drop <- sapply(unique(a$id),function(k)gm(r[a$id!=k]))
  worst <- which.max(risk/a$Spline)
  c(regCV=gm(reg/a$Spline),medianPlacement=median(r),bestID=as.numeric(names(which.min(bylaw))),
    bestPlacement=min(bylaw),dropMin=min(drop),dropMax=max(drop),worstCVid=a$id[worst],
    worstCVn=a$n[worst],weightedByCV=sum(risk)/sum(a$Spline))
})),3))
