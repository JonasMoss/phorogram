# A tube that varies with x, f = 1/2 + x. Rscript oracle/sim/tautstring-tube/vary.R   (about a minute, one core; writes vary.csv)
# steps: radius jumps N times between 0.5 and 1 (times n^(-1/2)). zigzag: radius between 0.5 and 1 with slope +-lambda n^(-1/3).
# excess.s: without noise a jump of size d costs (2^(3/2)/3) f'^(1/2) d^(3/2), minus the usual loss on the width sqrt(2d/f').
source("oracle/sim/tautstring-tube/tube.R"); source("oracle/sim/tautstring-tube/laws.R"); law <- laws$linear; G <- .6641287; out <- NULL
tri <- function(u) 1-abs(u%%2-1)
for(n in c(1e4,1e5,1e6)){ R <- c("10000"=400,"1e+05"=100,"1e+06"=16)[as.character(n)]; k <- n^(2/3)/law$J; d <- .5/sqrt(n)
  tubes <- c(list(constant=function(x) 0*x+.5), setNames(lapply(c(2,4,8), function(N) function(x) ifelse(floor(x*(N+1))%%2==0,.5,1)), paste0("steps",c(2,4,8))),
    setNames(lapply(c(.5,1), function(l) function(x) .5+.5*tri(x*l*n^(1/6)/.5)), paste0("zigzag",c(.5,1))))
  z <- sapply(seq_len(R), function(r){ set.seed(99000000+r); x <- sort(law$draw(n)); sapply(tubes, function(e){ a <- fixed(x, e(x)/sqrt(n)); c(loss(a$t,a$s,law), loss(a$t,a$h,law)) }) }, simplify="array")
  m <- apply(z,1:2,mean)*k; s <- apply(z[1,,]-rep(z[1,1,],each=length(tubes)),1,sd)*k/sqrt(R)
  N <- as.numeric(sub("[a-z]+","",names(tubes))); th <- ifelse(grepl("steps",names(tubes)), N*k*(2^1.5/3*d^1.5 - G*n^(-2/3)*law$J*sqrt(2*d)), ifelse(grepl("zig",names(tubes)), N^2/law$J, 0))
  out <- rbind(out, data.frame(row.names=NULL, n, tube=names(tubes), reps=R, slope=m[1,], share=m[2,], excess.s=m[1,]-m[1,1], predicted=th, se=s)) }
print(out,digits=3,row.names=FALSE); write.csv(out,"oracle/sim/tautstring-tube/vary.csv",row.names=FALSE)
