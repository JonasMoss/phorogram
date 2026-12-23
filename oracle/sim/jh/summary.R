d <- read.csv("runs.csv")
methods <- c("equal","warped","selected","cv","adapt","sj")
se <- function(x) sd(x)/sqrt(length(x))
summ <- function(z) {
  base <- mean(z$oracle)
  do.call(rbind,lapply(methods,function(key) {
    x <- z[[key]]
    ratio <- mean(x)/base
    data.frame(id=z$id[1],n=z$n[1],method=key,oracle=base,mise=mean(x),
               ratio=ratio,se_ratio=se(x-ratio*z$oracle)/base,
               delta_selected=mean(x-z$selected),se_selected=se(x-z$selected),
               delta_sj=mean(x-z$sj),se_sj=se(x-z$sj))
  }))
}
s <- do.call(rbind,lapply(split(d,list(d$id,d$n)),summ))
write.csv(s,"summary.csv",row.names=FALSE)
for (n in unique(d$n)) {
  z <- s[s$n==n,]
  mat <- xtabs(ratio~id+method,z)[,methods]
  print(round(mat,2))
  print(round(apply(mat,2,median),2))
  print(colSums(mat==apply(mat,1,min)))
  print(colSums(mat<mat[,"selected"]))
}
print(with(s,table(method,delta_selected < -2*se_selected)))
