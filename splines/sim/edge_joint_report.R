d <- read.csv("sim/edge_joint_runs.csv")
stopifnot(nrow(d)==4800,all(table(d$law,d$n)==200))
fit <- c("Plain","Known","Moments","Count","Local","Global","Fine","Joint","JointFine",
         "LogPlain","LogKnown","LogCount","LogLocal")
m <- aggregate(d[,fit],d[c("law","n")],mean)
gm <- function(x)exp(mean(log(x)))
methods <- c("Moments","Count","Local","Global","Fine")
for(j in methods){
  a <- d[[paste0(j,"A")]]
  b <- d[[paste0(j,"B")]]
  d[[paste0(j,"MSE")]] <- ((a-d$KnownA)^2+(b-d$KnownB)^2)/2
  d[[paste0(j,"clip")]] <- (a<=-.4899999 | b<=-.4899999 | a>=3.9999999 | b>=3.9999999)
}
err <- paste0(methods,"MSE")
clip <- paste0(methods,"clip")
r <- aggregate(d[c(err,clip)],d[c("law","n")],mean)
stopifnot(identical(m[1:2],r[1:2]))
write.csv(cbind(m,r[-(1:2)]),"sim/edge_joint_means.csv",row.names=FALSE)
cat("Exponent RMSE and boundary rates\n")
print(round(sqrt(colMeans(d[err])),3))
print(round(colMeans(d[clip]),3))
print(round(do.call(rbind,lapply(split(d,d$law),function(t)sqrt(colMeans(t[err])))),3))
cat("Integrated loss\n")
for(omit in list(character(),"Shoulder",c("Shoulder","Bump"))){
  rows <- m[!m$law %in% omit,]
  cat("Joint loss ratios excluding",paste(omit,collapse=" and "),"\n")
  print(round(sapply(rows[fit],function(x)gm(rows$Joint/x)),3))
}
print(aggregate(d[c("LocalA","GlobalA","LocalB","GlobalB")],d["law"],mean))
print(round(rbind(gm_vs_count=sapply(m[fit],function(x)gm(x/m$Count)),
 arithmetic=colMeans(m[fit]),wins=sapply(m[fit],function(x)sum(x<m$Count))),4))
print(round(do.call(rbind,lapply(split(m,m$law),function(s)sapply(s[fit],function(x)gm(x/s$Count)))),3))
print(round(do.call(rbind,lapply(split(m,m$n),function(s)sapply(s[fit],function(x)gm(x/s$Count)))),3))
cat("Interior bump\n")
print(aggregate(d[c("MomentsA","CountA","LocalA","GlobalA","FineA")],d[c("law","n")],mean)[m$law=="Bump",])
print(m[m$n==1000,])
for(j in c("Global","Joint","Fine","JointFine")){
 for(k in c("Count","Local","Plain","Global","LogLocal","LogPlain","LogKnown","LogCount")){
  g <- interaction(d$law,d$n)
  a <- d[[j]]; b <- d[[k]]
  se <- sqrt(sum(tapply(a/ave(a,g)-b/ave(b,g),g,var))/200)/24
  x <- m[[j]]/m[[k]]
  cat(j,"vs",k,"wins",sum(x<1),"ratio and 95% simulation interval",
      round(gm(x)*exp(c(0,-1.96,1.96)*se),3),"\n")
 }
}
