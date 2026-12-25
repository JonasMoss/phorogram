# Monte Carlo uncertainty conditional on the ten fixed test densities.
# Within each density, bootstrap whole rows to retain pairing across fits.
set.seed(20261221)
B <- 1000L
# The projection uses the cross-validated pilot.
cv <- read.csv(gzfile("sim/bd/cv-runs.csv.gz"))
methods <- c("CV","oracle","FD","Wand","BR","RMG")
ratios <- function(m) cbind(m[,1]/m[,2],m[,3:6,drop=FALSE]/m[,1])
summarize_n <- function(d){
  groups <- split(d,d$id)
  estimates <- lapply(groups,function(g){
    v <- as.matrix(g[order(g$rep),methods])
    stopifnot(all(is.finite(v)),all(v>0))
    r <- nrow(v)
    weights <- replicate(B,tabulate(sample.int(r,r,TRUE),nbins=r))
    ratios(rbind(colMeans(v),crossprod(weights,v)/r))
  })
  med <- apply(simplify2array(estimates),c(1,2),median)
  data.frame(n=d$n[1],method=c("CV/oracle",paste0(methods[3:6],"/CV")),
    estimate=as.numeric(med[1,]),mcse=apply(med[-1,],2,sd),row.names=NULL)
}
for(prefix in c("","small-")){
  d <- merge(read.csv(paste0("sim/bd/",prefix,"runs.csv")),cv,by=c("id","n","rep","seed"))
  stopifnot(nrow(d)==if(prefix=="") 3000 else 50000)
  out <- lapply(split(d,d$n),summarize_n)
  rows <- vapply(out,function(z)paste0(paste(c(z$n[1],
    sprintf("%.2f\\,(%s)",z$estimate,ifelse(z$mcse<.005,sprintf("%.3f",z$mcse),
      sprintf("%.2f",z$mcse)))),collapse=" & ")," \\\\"),"")
  writeLines(c(rows,"\\bottomrule"),paste0("note/",prefix,"uncertainty.tex"))
  write.csv(do.call(rbind,out),paste0("sim/bd/",prefix,"uncertainty.csv"),row.names=FALSE)
  if(prefix=="small-"){
    # Pool the same number of draws from each density. Compare the two
    # histograms on each draw, without selecting a winner across methods.
    wins <- vapply(split(d,d$n),function(g){
      v <- colMeans(as.matrix(g[,methods[3:6]])>g$CV)
      paste0(paste(c(g$n[1],sprintf("%.1f",100*v)),collapse=" & ")," \\\\")
    },"")
    writeLines(c(wins,"\\bottomrule"),"note/wins.tex")
  }
}
