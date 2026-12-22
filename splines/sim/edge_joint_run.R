source("sim/edge_joint_study.R")
jobs <- expand.grid(id=seq_along(edge_laws),n=c(250,1000,5000))
batch <- function(i){
  cat("Setting",i,"\n")
  edge_batch(jobs$id[i],jobs$n[i],200)
}
workers <- as.integer(Sys.getenv("EDGE_WORKERS","1"))
if(workers>1L){
  pool <- parallel::makeCluster(workers)
  parallel::clusterExport(pool,c("jobs","batch"))
  invisible(parallel::clusterEvalQ(pool,{source("sim/edge_joint_study.R");NULL}))
  rows <- tryCatch(parallel::parLapplyLB(pool,seq_len(nrow(jobs)),batch),
                   finally=parallel::stopCluster(pool))
}else rows <- lapply(seq_len(nrow(jobs)),batch)
d <- do.call(rbind,rows)
write.csv(d,"sim/edge_joint_runs.csv",row.names=FALSE)
cat("Worst projected gradient",max(d$kkt,d$kkt2,d$kktfixed),"local warnings",sum(d$fallback),"\n")
