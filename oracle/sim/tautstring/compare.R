# Taut string on the samples of oracle/sim/bd (same seeds). The losses of the other methods are the
# stored ones. Rscript oracle/sim/tautstring/compare.R [cores]
source("oracle/sim/tautstring/lib.R")
cores <- as.integer(commandArgs(TRUE)[1]); if(is.na(cores)) cores <- 1
s <- read.csv("oracle/sim/bd/small-runs.csv"); L <- read.csv("oracle/sim/bd/runs.csv")
cn <- c("id","n","rep","seed","SJ","oracle","FD","Wand","BR","RMG")
d <- rbind(s[,cn], L[,cn])
cv <- read.csv(gzfile("oracle/sim/bd/cv-runs.csv.gz")); d <- d[d$n<=5000,]
d$label <- c("4"="Laplace","5"="logistic","6"="Cauchy","7"="Gumbel","10"="Pareto","11"="normal","21"="far bump",
  "22"="skewed bimodal","23"="claw","24"="smooth comb")[as.character(d$id)]
d <- merge(d, cv[,c("seed","CV")], by="seed")
z <- do.call(rbind, parallel::mclapply(seq_len(nrow(d)), function(i){
  set.seed(d$seed[i]); law <- bd_law(d$id[i]); x <- law$draw(d$n[i])
  a <- if(d$n[i]<=5000) ts_auto(x) else NULL; if(is.null(a)) c(NA,NA,NA) else c(ise(a,law), length(a$h), a$modes)
}, mc.cores=cores))
d$TS <- z[,1]; d$bins <- z[,2]; d$modes <- z[,3]
cat("failed fits:", sum(is.na(d$TS)), "of", nrow(d), "\n")
m <- c("oracle","CV","SJ","TS","FD","Wand","BR","RMG")
a <- aggregate(d[,c(m,"bins","modes")], d[,c("id","label","n")], mean, na.rm=TRUE)
a <- a[order(a$n,a$id),]; write.csv(a, "oracle/sim/tautstring/compare.csv", row.names=FALSE)
r <- a; r[,m] <- r[,m]/r$oracle
cat("Median over the densities of MISE / MISE of the oracle\n")
print(aggregate(r[,m[-1]], r["n"], median), digits=3)
cat("Densities where TS has smaller MISE than CV, and than SJ\n")
print(aggregate(cbind(TS_CV=a$TS<a$CV, TS_SJ=a$TS<a$SJ, TS_BR=a$TS<a$BR, all=1), a["n"], sum))
print(r[r$n %in% c(250,1000,4096),c("label","n",m[-1],"bins","modes")], digits=3, row.names=FALSE)
