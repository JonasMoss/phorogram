# Paired second pass after diagnosing sensitivity of bw.SJ on the outlier law.
source("sim/whole/study.R")
follow <- function(z){
  set.seed(z$seed)
  law <- laws[[z$id]]
  x <- law$draw(z$n)
  g <- line_grid(x)
  bw <- line_bw(x,g,"sj_core")
  fit <- function(v){
    ix <- line_path(v,line_mass(x,v,bw$b))
    constant(v,law)+loss(v,law$F(v$t),ix)
  }
  base <- if(z$n==65536)fit(g) else z$sj
  fine <- wide <- NA_real_
  if(z$rep<=30){
    fine <- fit(line_grid(x,k=2*g$k))
    wide <- fit(line_grid(x,M=2*g$M))
  }
  data.frame(seed=z$seed,sj_res=base,bw_res=bw$b,res_fallback=as.integer(bw$fallback),
             sj_fine=fine,sj_wide=wide)
}
if(sys.nframe()==0){
 lib <- normalizePath(commandArgs(TRUE)[1],mustWork=TRUE)
 x <- read.csv("sim/whole/runs.csv")
 cl <- parallel::makeCluster(8)
 parallel::clusterExport(cl,"lib")
 invisible(parallel::clusterEvalQ(cl,{source("sim/whole/follow.R");dyn.load(lib)}))
 jobs <- split(x,seq_len(nrow(x)))
 r <- parallel::parLapplyLB(cl,jobs,follow,chunk.size=10)
 parallel::stopCluster(cl)
 write.csv(do.call(rbind,r),"sim/whole/follow.csv",row.names=FALSE)
}
