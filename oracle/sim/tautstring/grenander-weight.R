# Grenander estimator, uniform density: squared error with and without the weight x, for literature/taut-string.md.
# Rscript oracle/sim/tautstring/grenander-weight.R
set.seed(1)
# exact weighted and plain squared error of Grenander for uniform, and the KS statistic
one <- function(n){ x<-c(0,sort(runif(n))); F<-(0:n)/n; k<-1; i<-1
  while(i<=n){ s<-(F[(i+1):(n+1)]-F[i])/(x[(i+1):(n+1)]-x[i]); i<-i+max(which(s==max(s))); k<-c(k,i) }
  t<-c(x[k],1); h<-c(diff(F[k])/diff(x[k]),0); m<-length(t)
  c(w=sum((h-1)^2*(t[-1]^2-t[-m]^2)/2), plain=sum((h-1)^2*diff(t)), ks=max(abs(F[-1]-x[-1]),abs(F[-(n+1)]-x[-1]))) }
for(n in c(1,10,100,1000)){ r<-replicate(if(n>100)1000 else 10000,one(n)); cat(n,"weighted",mean(r[1,]),"bound",2/sqrt(n),"| max of weighted/(2KS)",max(r[1,]/2/r[3,]),"| plain mean",mean(r[2,]),"median",median(r[2,]),"max",max(r[2,]),"\n") }
