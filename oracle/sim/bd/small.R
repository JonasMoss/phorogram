# Main paper experiment. The original large-sample study retains its seeds.
source("sim/bd/study.R")
sizes <- c(20L,50L,100L,250L,1000L)
run_small <- function(lib){
  cl <- parallel::makeCluster(8)
  on.exit(parallel::stopCluster(cl))
  parallel::clusterExport(cl,"lib",envir=environment())
  invisible(parallel::clusterEvalQ(cl,{
    source("sim/bd/study.R")
    dyn.load(lib)
    stopifnot(is.loaded("whole_dp"))
    NULL
  }))
  jobs <- expand.grid(id=bd_ids,n=sizes,batch=0:19)
  dir.create("../.lake/bd-small",recursive=TRUE,showWarnings=FALSE)
  z <- parallel::parLapplyLB(cl,split(jobs,seq_len(nrow(jobs))),function(j){
    path <- sprintf("../.lake/bd-small/%d_%d_%d.rds",j$id,j$n,j$batch)
    part <- do.call(rbind,lapply(1:50,function(k){
      r <- j$batch*50L+k
      seed <- 20000000L+j$id*2000000L+j$n*1000L+r
      bd_trial(j$id,j$n,r,seed)
    }))
    saveRDS(part,path)
    part
  },chunk.size=1)
  d <- do.call(rbind,z)
  stopifnot(nrow(d)==50000,!anyDuplicated(d$seed),all(table(d$id,d$n)==1000),
            !any(d$seed %in% read.csv("sim/bd/runs.csv")$seed))
  write.csv(d,"sim/bd/small-runs.csv",row.names=FALSE)
  print(colSums(is.na(d)))
  print(aggregate(wand_warn~n,d,sum))
}
if(sys.nframe()==0) run_small(normalizePath(commandArgs(TRUE)[1],mustWork=TRUE))
