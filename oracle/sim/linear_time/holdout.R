# Follow-up after inspecting unit-summary.csv. Same iid prefix across the
# 500/512 threshold. Fresh seeds, no reuse of the exploratory replicates.
source("sim/linear_time/study.R")
dyn.load(commandArgs(TRUE)[1])

one <- function(law,x){
  n <- length(x)
  models <- spline_menu(x,0,1)
  score <- function(mult) {
    g <- mult*2^models$k*(models$k+1)
    t <- grid(g)
    N <- c(0,cumsum(tabulate(findInterval(x,t),nbins=g)))
    measure_grid(N,t,law$cdf(t),n,law$norm2,models)
  }
  v <- c(score(1)[c("base","wide")],combined=unname(score(4)["wide"]))
  if(n!=500) return(v)
  # Same 500 data values. Force only the cap and grid used at 512.
  next_model <- spline_menu(x,0,1,extra=1L)
  t <- grid(32)
  N <- c(0,cumsum(tabulate(findInterval(x,t),nbins=32)))
  a <- measure_grid(N,t,law$cdf(t),n,law$norm2,next_model)
  c(v,grid_only=unname(a["base"]),both=unname(a["wide"]))
}

holdout <- function(i){
  law <- catalog$unit[[i]]
  set.seed(7824100+i)
  v <- replicate(200,{
    x <- law$draw(512)
    z <- one(law,x[1:500])
    c(z[1:3],one(law,x),z[4:5])
  })
  mse <- rowMeans(v)
  ratio <- function(i,j){
    r <- mse[i]/mse[j]
    c(r,sd(v[i,]-r*v[j,])/mse[j]/sqrt(ncol(v)))
  }
  rownames(v) <- names(mse) <- paste0(names(mse),c(rep(c(500,512),each=3),500,500))
  out <- c(mse,unname(ratio(3,1)),unname(ratio(6,4)),unname(ratio(4,1)),unname(ratio(6,3)),
           unname(ratio(7,1)),unname(ratio(8,1)),unname(ratio(4,8)))
  names(out)[9:16] <- c("combined_vs_base500","se500","combined_vs_base512","se512",
                        "base512_vs_500","se_base","combined512_vs_500","se_combined")
  names(out)[17:22] <- c("grid_only_ratio","grid_se","both_ratio","both_se",
                         "added_data_ratio","data_se")
  data.frame(id=names(catalog$unit)[i],pairs=ncol(v),t(out))
}
res <- do.call(rbind,lapply(1:6,holdout))
print(res,digits=3,row.names=FALSE)
write.csv(res,"sim/linear_time/holdout.csv",row.names=FALSE)
