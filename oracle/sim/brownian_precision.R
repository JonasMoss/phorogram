# Fixed design. Use only once all path IDs are present.
x <- read.csv("sim/brownian_precision.csv")
Tlen <- 1024L
N <- 1024L
h <- 1/256
d <- .005
stopifnot(nrow(x)==N, identical(sort(x$rep),seq_len(N)),
          all(x$res==1/h), all(x$spacing==d),all(is.finite(as.matrix(x))),
          all(x$pinned>=x$free), all(x$free>=0))
x <- x[order(x$rep),]
mid <- (x$free+x$pinned)/2
se <- function(y) sd(y)/sqrt(length(y))
v <- 1/(N*Tlen)
s <- sqrt(2*log(40)*v)
# See brownian-constant.md, sections 4 and 5. These bounds are for
# the limiting constant under ideal sampling of the Brownian ranges.
lo <- max(0,sqrt(max(0,mean(x$free)-d))-h-s)^2
hi <- (sqrt(mean(x$pinned))+h+s)^2+v
out <- data.frame(paths=N,horizon=Tlen,time_step=h,height_step=d,
  free=mean(x$free),free_mcse=se(x$free),pinned=mean(x$pinned),
  pinned_mcse=se(x$pinned),midpoint=mean(mid),midpoint_mcse=se(mid),
  boundary_gap=mean(x$pinned-x$free),gap_mcse=se(x$pinned-x$free),
  lower95=lo,upper95=hi)
write.csv(out,"sim/brownian_precision_summary.csv",row.names=FALSE)
print(t(out),digits=9)
cat(sprintf("Conservative 95%% interval rounded outwards [%.4f, %.4f]\n",
            floor(lo*1e4)/1e4,ceiling(hi*1e4)/1e4))
cat(sprintf("Ratio to the deterministic coefficient %.5f\n",
            mean(mid)/(1.5/6^(1/3))))
