x=read.csv("sim/brownian_constant.csv")
stopifnot(all(table(x$rep,x$T,x$res)==1),nrow(x)==2560,all(x$free<=x$pinned))
for(v in c("pinned","free")){
 z=tapply(x[[v]],list(x$rep,x$T,x$res),mean)
 stopifnot(all(z[,,2:5]<=z[,,1:4]+1e-10))
 print(apply(z,2:3,mean))
 print(sd(z[,4,5])/sqrt(128))
 for(i in 3:5) print(mean(2*z[,4,i]-z[,3,i]))
}
