# Run at root. All stored costs are per unit time.
small <- read.csv("sim/brownian_range.csv")
long <- read.csv("sim/brownian_long.csv")
stopifnot(nrow(long)==768, all(sort(long$rep)==1:768),all(long$res==128),
          all(long$spacing==.01),all(long$free<=long$pinned),
          nrow(small)==512,all(small$free<=small$pinned))
stats <- function(v)c(mean=mean(v),se=sd(v)/sqrt(length(v)))
print(aggregate(cbind(pinned,free)~res+spacing,small,stats))
print(sapply(long[c("pinned","free")],stats))
print(stats((long$pinned+long$free)/2))
# Gaussian concentration and Poincare for root mean cost on ideal paths
h <- 1/128
spacing <- .01
L2 <- 1/(128*nrow(long))
s <- sqrt(2*log(40)*L2)
print(c(lower=max(0,sqrt(max(0,mean(long$free)-spacing))-h-s)^2,
        upper=(sqrt(mean(long$pinned))+h+s)^2+L2))
