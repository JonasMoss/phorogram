# Run from project root after oracle_runs.csv and oracle_fine.csv are generated.
I <- c(linear=integrate(function(x)(.5+x)^(2/3),0,1,rel.tol=1e-11)$value,
       quadratic=integrate(function(x)((.5+1.5*x^2)*3*x)^(2/3),0,1,rel.tol=1e-11)$value)
print(I)
x <- read.csv("sim/oracle_runs.csv")
y <- read.csv("sim/oracle_fine.csv")
stopifnot(nrow(y)==1152, !anyDuplicated(y[c("rep","model","n","grid")]))
check <- merge(x,y,by=c("rep","model","n","grid"))
stopifnot(nrow(check)==192,max(abs(check$ise.x-check$ise.y))<1e-12)
z <- rbind(x,y[y$grid!=2,])
z$C <- z$ise*z$n^(2/3)/I[z$model]
s <- aggregate(C~model+n+grid,z,function(v)c(mean=mean(v),se=sd(v)/sqrt(length(v)),runs=length(v)))
print(subset(s,n>=2048),digits=4)
write.csv(s,"sim/oracle_constants.csv",row.names=FALSE)
for(m in names(I)){
 t <- subset(y,model==m & n==4096)
 a <- with(t,tapply(ise,list(rep,grid),mean))*256/I[m]
 print(colMeans(a))
 print(apply(a,2,sd)/sqrt(48))
 print(mean(a[,1]-a[,3]))
}
