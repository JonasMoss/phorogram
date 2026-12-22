source("sim/methods.R")
source("sim/balanced.R")
B <- 200
out <- list()
for (i in seq_along(laws)) for(n in c(1024,4096,16384)) {
  law <- laws[[i]]
  set.seed(871923+1000000*i+n)
  a <- replicate(B,{
    x <- law$draw(n)
    b <- balanced_hist(x)
    stopifnot(abs(sum(b$y*diff(b$t))-1)<1e-10,min(b$y)>=0)
    r <- hist_fit(x[-seq_len(floor(n/5))],grid(length(b$y)))
    c(hist_ise(b,law),hist_ise(pilot(x,TRUE,pooled=TRUE),law),hist_ise(r,law),length(b$y))
  })
  D <- a[1,]-a[2,]
  E <- a[1,]-a[3,]
  out[[length(out)+1]] <- data.frame(target=names(laws)[i],n=n,balanced=mean(a[1,]),pooled=mean(a[2,]),regular=mean(a[3,]),bins=mean(a[4,]),delta=mean(D),se=sd(D)/sqrt(B),placement=mean(E),placement_se=sd(E)/sqrt(B))
}
z <- do.call(rbind,out)
write.csv(z,"sim/results/balanced.csv",row.names=FALSE)
print(round(1000*as.matrix(z[,c(3:5,7:8)]),2))
