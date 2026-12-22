# Projection with a cross-validated pilot on the samples of small.R and study.R.
# Rscript sim/bd/cv.R PATHS_LIB CV_LIB n[,n...] [first rep] [last rep] [ids]
# Writes one file per n and replicate range to ../.lake/bd-cv. See cv-report.R.
# The sample, the oracle loss and the Sheather-Jones loss are recomputed and
# must agree with the stored runs.
source("../splines/sim/audit_lib.R")
source("sim/whole/hist.R")
source("sim/bd/laws.R")
# eval_grid from study.R, without the packages that the competitors need.
for(e in parse("sim/bd/study.R")) if(is.call(e) && identical(e[[2]],quote(eval_grid))) eval(e)
cv_grid <- function(n,ratio=2^(-1/4)) ratio^(0:floor(-log(n)/log(ratio)+1e-9))
cv_score <- function(x,b,exact=length(x)<=5000)
  .C("lscv",length(x),as.double(sort(x)),length(b),as.double(b),as.integer(exact),out=double(length(b)))$out
cv_bw <- function(x,b=cv_grid(length(x))) b[which.min(cv_score(x,b))]
cv_trial <- function(row){
  set.seed(row$seed)
  law <- bd_law(row$id); n <- row$n; x <- law$draw(n)
  g <- eval_grid(x,row$id); F <- law$cdf(g$t); ta <- g$tail
  offset <- law$norm2+sum(ta$height*(ta$count/n-2*(law$cdf(ta$right)-law$cdf(ta$left))))
  fit <- function(q){ ix <- line_path(g,q); p <- diff(g$N[ix])/n
    c(offset+sum(p/diff(g$t[ix])*(p-2*diff(F[ix]))),sum(p>0)+nrow(ta)) }
  b <- cv_grid(n); s <- cv_score(x,b); bw <- b[which.min(s)]
  two <- seq(1,length(b),by=4); bw2 <- b[two][which.min(s[two])]
  cv <- fit(line_mass(x,g,bw))
  cv2 <- if(bw2==bw) cv else fit(line_mass(x,g,bw2))
  sj <- fit(line_mass(x,g,stats::bw.SJ(x))); oracle <- fit(F)
  data.frame(id=row$id,n,rep=row$rep,seed=row$seed,CV=cv[1],bw_cv=bw,bins_cv=cv[2],
    CV2=cv2[1],bw_cv2=bw2,err_SJ=sj[1]-row$SJ,err_oracle=oracle[1]-row$oracle)
}
if(sys.nframe()==0){
  a <- commandArgs(TRUE); dyn.load(a[1]); dyn.load(a[2])
  sizes <- as.numeric(strsplit(a[3],",")[[1]])
  lo <- if(length(a)>3) as.numeric(a[4]) else 1; hi <- if(length(a)>4) as.numeric(a[5]) else 1000
  d <- rbind(read.csv("sim/bd/small-runs.csv"),read.csv("sim/bd/runs.csv"))
  d <- d[d$n %in% sizes & d$rep>=lo & d$rep<=hi,]
  if(length(a)>5) d <- d[d$id %in% as.numeric(strsplit(a[6],",")[[1]]),]
  z <- do.call(rbind,lapply(seq_len(nrow(d)),function(i) cv_trial(d[i,])))
  dir.create("../.lake/bd-cv",recursive=TRUE,showWarnings=FALSE)
  write.csv(z,sprintf("../.lake/bd-cv/%s_%d_%d_%s.csv",gsub(",","-",a[3]),lo,hi,if(length(a)>5) gsub(",","-",a[6]) else "all"),row.names=FALSE)
  cat(a[3],lo,hi,nrow(z),"max |error| SJ",max(abs(z$err_SJ)),"oracle",max(abs(z$err_oracle)),"\n")
}
