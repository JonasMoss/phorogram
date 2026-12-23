# Rscript sim/linear_time/study.R ../.lake/linear_spline.so [workers] [rep limit]
# Run from oracle/. Use the existing seeds, CDFs, norms, grids and exterior cells.
source("sim/bd/cv.R")
source("sim/linear_time/spline.R")

measure_grid <- function(N,t,F,n,offset,models){
  p <- N/n
  g <- length(p)-1L
  score <- function(target){
    ix <- spline_path(p,target)
    mass <- diff(N[ix])/n
    c(offset+sum(mass/diff(t[ix])*(mass-2*diff(F[ix]))),sum(mass>0))
  }
  o <- score(F)
  a <- score(spline_mass(models$base,g))
  b <- if(models$wide$j==models$base$j) a else score(spline_mass(models$wide,g))
  stopifnot(o[1]>=-1e-11,a[1]>=o[1]-1e-10,b[1]>=o[1]-1e-10)
  c(oracle=o[1],base=a[1],wide=b[1],bins=a[2],wide_bins=b[2])
}

unit_cell <- function(i,cap){
  id <- names(catalog$unit)[1+(i-1)%/%4]
  n <- c(100,500,2000,10000)[1+(i-1)%%4]
  law <- catalog$unit[[id]]
  set.seed(572341+i)
  a <- sapply(seq_len(min(120,cap)),function(rep){
    x <- law$draw(n)
    models <- spline_menu(x,0,1)
    evaluate <- function(mult){
      g <- mult*2^models$k*(models$k+1)
      t <- grid(g)
      N <- c(0,cumsum(tabulate(findInterval(x,t),nbins=g)))
      measure_grid(N,t,law$cdf(t),n,law$norm2,models)
    }
    b <- evaluate(1)
    f <- evaluate(4)
    stopifnot(f["oracle"]<=b["oracle"]+1e-10)
    c(b,setNames(f,paste0("fine_",names(f))),j=models$base$j,
      wide_j=models$wide$j,checkBR=if(rep %in% c(1,min(120,cap))) hist_ise(br_unit(x),law) else NA_real_)
  })
  data.frame(id,n,rep=seq_len(ncol(a)),t(a))
}

line_cell <- function(d){
  id <- d$id[1]
  n <- d$n[1]
  law <- bd_law(id)
  a <- vapply(d$seed,function(seed){
    set.seed(seed)
    x <- law$draw(n)
    g <- eval_grid(x,id)
    ta <- g$tail
    off <- law$norm2+sum(ta$height*(ta$count/n-2*(law$cdf(ta$right)-law$cdf(ta$left))))
    models <- spline_menu(x,-g$M,2*g$M)
    out <- measure_grid(g$N,g$t,law$cdf(g$t),n,off,models)
    out[c("bins","wide_bins")] <- out[c("bins","wide_bins")]+nrow(ta)
    c(out,j=models$base$j,wide_j=models$wide$j)
  },numeric(7))
  stopifnot(max(abs(a["oracle",]-d$oracle))<1e-10)
  data.frame(d[c("id","n","rep","seed")],t(a))
}

if(sys.nframe()==0){
  args <- commandArgs(TRUE)
  dyn.load(args[1])
  cores <- if(length(args)>1) as.integer(args[2]) else 2L
  cap <- if(length(args)>2) as.integer(args[3]) else 1000L
  run <- function(jobs,fun){
    out <- parallel::mclapply(jobs,fun,mc.cores=cores,mc.set.seed=FALSE)
    stopifnot(all(vapply(out,is.data.frame,TRUE)))
    do.call(rbind,out)
  }
  dest <- "../.lake/spline-study"
  dir.create(dest,recursive=TRUE,showWarnings=FALSE)
  save_results <- function(x,file){
    con <- gzfile(file.path(dest,file),"w")
    write.csv(x,con,row.names=FALSE)
    close(con)
    cat(file,nrow(x),"paired fits\n")
  }
  u <- run(1:24,function(i)unit_cell(i,cap))
  old <- subset(read.csv("../splines/sim/audit/runs.csv"),s=="unit")
  check <- merge(u,old,by=c("id","n","rep"))
  stopifnot(nrow(check)==nrow(u),sum(is.finite(check$checkBR))==24*min(2,cap),
            max(abs(check$BR-check$checkBR),na.rm=TRUE)<1e-10)
  save_results(u,"unit.csv.gz")
  d <- rbind(read.csv("sim/bd/small-runs.csv"),read.csv("sim/bd/runs.csv"))
  d <- d[d$rep<=cap,]
  jobs <- split(d,list(d$id,d$n),drop=TRUE)
  # Interleave large and small jobs across workers.
  l <- run(jobs,line_cell)
  stopifnot(nrow(l)==nrow(d),!anyDuplicated(l$seed))
  save_results(l,"line.csv.gz")
}
