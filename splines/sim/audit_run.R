# Run from the project root. See histogram-audit.md for RMG source.
library(parallel)
dir.create("sim/audit",showWarnings=FALSE)
dir.create(".lake",showWarnings=FALSE)
cluster <- makeCluster(4)
invisible(clusterEvalQ(cluster,{
  source("sim/audit_lib.R")
  if(requireNamespace("histogram",quietly=TRUE)){
    stopifnot(packageVersion("histogram")==package_version("0.0-25"))
    histogram <- histogram::histogram
  }else{
    files <- list.files("../.lake/histogram/R","[.]R$",full.names=TRUE)
    stopifnot(length(files)==8)
    for(f in files)source(f)
  }
  NULL
}))
runs <- parLapplyLB(cluster,1:72,function(i){
 d <- audit_cell(i)
 saveRDS(d,sprintf("../.lake/audit_%02d.rds",i))
 d
},chunk.size=1)
stopCluster(cluster)
write.csv(do.call(rbind,runs),"sim/audit/runs.csv",row.names=FALSE)
