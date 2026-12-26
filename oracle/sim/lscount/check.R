suppressMessages(library(histogram,lib.loc=NULL))
bad<-0
for(s in 1:12){set.seed(s);n<-c(150,300)[1+s%%2];y<-c(rbeta(n*.7,2,3),runif(n*.3,.4,.45));y<-sort((y-min(y))/(max(y)-min(y)));write(format(y,digits=17),"chk.txt",ncolumns=1)
z<-system2("./penalty",c("chk.txt","1"),stdout=TRUE)
for(k in 1:2){h<-suppressMessages(histogram(y,type="irregular",penalty="penB",greedy=k==2,verbose=FALSE,plot=FALSE));u<-as.numeric(strsplit(sub(".*: ","",z[k])," ")[[1]]);ok<-length(h$counts)==length(diff(u))&&all(h$counts==diff(u));cat(s,n,k==2,length(h$counts),ok,"\n")}}
