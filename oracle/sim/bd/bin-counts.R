# From the project root, pass the DLL built from sim/whole/paths.cpp.
# Reconstruct the same paired samples as the main and supplemental studies.
source("sim/bd/study.R")
args <- commandArgs(TRUE)
if(length(args)) dyn.load(args[1])

# Deterministic oracle on the identical grid. The expected contribution
# excluding integral f^2 is (p(1-p)/n - p^2)/width, for true bin mass p.
pre_path <- function(t,F,n){
  m <- length(t)
  cost <- parent <- numeric(m)
  for(j in 2:m){
    i <- seq_len(j-1L)
    p <- F[j]-F[i]
    v <- cost[i]+(p*(1-p)/n-p^2)/(t[j]-t[i])
    parent[j] <- which.min(v)
    cost[j] <- v[parent[j]]
  }
  ix <- m
  while(ix[1]>1) ix <- c(parent[ix[1]],ix)
  ix
}
collect <- function(d){
  law <- bd_law(d$id[1])
  n <- d$n[1]
  # Fixed interior edges for the whole group.
  t <- line_grid(rep(0,n))$t
  F <- law$cdf(t)
  fixed <- pre_path(t,F,n)
  one <- function(r){
    set.seed(d$seed[r])
    x <- law$draw(n)
    g <- eval_grid(x,d$id[1])
    stopifnot(identical(g$t,t))
    ta <- g$tail
    offset <- law$norm2+sum(ta$height*(ta$count/n-2*diff_mass(law,ta)))
    stats <- function(ix){
      p <- diff(g$N[ix])/n
      c(loss=offset+sum(p/diff(t[ix])*(p-2*diff(F[ix]))),
        bins=sum(p>0)+nrow(ta),core=sum(p>0))
    }
    post <- stats(line_path(g,F))
    bw <- stats::bw.SJ(x)
    stopifnot(isTRUE(all.equal(bw,d$bw[r])))
    sj <- stats(line_path(g,line_mass(x,g,bw)))
    if(abs(sj[1]-d$SJ[r])>=1e-9) print(c(d$seed[r],sj[1],d$SJ[r]),digits=16)
    stopifnot(abs(post[1]-d$oracle[r])<1e-9,abs(sj[1]-d$SJ[r])<1e-9)
    pre <- stats(fixed)
    stopifnot(post[1] <= pre[1]+1e-10)
    c(pre[1],pre[2],post[2],sj[2],nrow(ta))
  }
  a <- t(vapply(seq_len(nrow(d)),one,numeric(5)))
  colnames(a) <- c("pre_loss","pre","post","pilot","tail")
  cbind(d[c("id","n","rep","seed")],a)
}
diff_mass <- function(law,ta) law$cdf(ta$right)-law$cdf(ta$left)
if(sys.nframe()==0){
saved <- rbind(read.csv("sim/bd/small-runs.csv"),read.csv("sim/bd/runs.csv"))
counts <- do.call(rbind,lapply(split(saved,list(saved$id,saved$n)),collect))
stopifnot(nrow(counts)==nrow(saved),setequal(counts$seed,saved$seed))
write.csv(counts,"sim/bd/bin-counts.csv",row.names=FALSE)
summ <- do.call(rbind,lapply(split(counts,list(counts$id,counts$n)),function(d){
  v <- d[c("pre","post","pilot","tail")]
  data.frame(id=d$id[1],n=d$n[1],B=nrow(d),t(colMeans(v)),
             t(vapply(v,sd,0)/sqrt(nrow(d))),t(vapply(v,median,0)))
}))
names(summ)[8:15] <- paste0(rep(c("se_","median_"),each=4),names(summ)[4:7])
write.csv(summ,"sim/bd/bin-summary.csv",row.names=FALSE)
print(subset(summ,id %in% c(11,6)),digits=4)
}
