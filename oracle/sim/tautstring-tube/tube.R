# pmden with a record of the tube. source() this file from the root of the repository.
.dir <- "oracle/sim/tautstring-tube"
local({ so <- file.path(tempdir(), paste0("tube", .Platform$dynlib.ext)); file.copy(file.path(.dir,"tube.c"), tempdir(), overwrite=TRUE)
  stopifnot(system2("R", c("CMD","SHLIB","-o",so,file.path(tempdir(),"tube.c")), stdout=FALSE)==0); dyn.load(so) })
# Bounds for the 19 increments of the Kuiper metrics that pmden uses, by sample size (rows). The table belongs to the
# GPL package ftnonpar, so it is not in this repository. The first run reads the numbers from the source of the package.
local({ to <- file.path(.dir,"bounds.csv"); if(!file.exists(to)){
  l <- readLines("https://raw.githubusercontent.com/cran/ftnonpar/master/R/pmden.R", warn=FALSE)
  i <- grep('^"kuipdiffbounds" <-', l); j <- grep('^"kuipdiffbounds.x" <-', l)
  v <- sub("\\.Dim.*", "", paste(l[(i+1):(j-1)], collapse=" ")); v <- as.numeric(regmatches(v, gregexpr("[0-9]+\\.[0-9]+", v))[[1]])
  stopifnot(length(v)==7*19); write.csv(matrix(v,7), to, row.names=FALSE) } })
bounds.n <- c(50,100,200,500,1000,2000,5000)
bounds.tab <- as.matrix(read.csv(file.path(.dir,"bounds.csv")))
bounds <- function(n) if(n>5000) bounds.tab[7,]*sqrt(5000/n) else apply(bounds.tab, 2, function(b) approx(bounds.n,b,n,rule=2)$y)
# Bounds for the counts: cells of S-mass 1/n with >= K observations, runs of >= L empty cells.
cellK <- function(n){ k <- 1; p <- exp(-1); s <- 2*p; while(log(s)<log(.95)/n){ k <- k+1; p <- p/k; s <- s+p }; k }
cellL <- function(n) floor(log(n))+3
vstring <- function(x, F, e){ n <- length(x)
  o <- .C("vstring", n, x, F, e, integer(n), double(n), integer(n), 0L, double(n)); i <- seq_len(o[[8]])
  list(k=o[[5]][i]+1L, Y=o[[6]][i], wall=o[[7]][i], S=o[[9]]) }
# Heights: slope of the string, share of the sample, and what pmden returns.
heights <- function(st, x, F){ w <- diff(x[st$k]); s <- diff(st$Y)/w; h <- diff(F[st$k])/w; d <- st$wall[-1]!=st$wall[-length(st$wall)]
  list(t=x[st$k], s=s, h=h, g=ifelse(d,h,s)) }
pmden_tube <- function(x, localsq=TRUE, factor=.9, maxit=20000){
  x <- sort(x); n <- length(x); F <- seq(0,1,length.out=n); b <- bounds(n); K <- as.integer(cellK(n)); L <- as.integer(cellL(n))
  e <- rep(.5,n); e[c(1,n)] <- 0; base <- .5; order <- 0L; ever <- logical(n); it <- 0L; first <- NULL; cl <- 0L; gp <- 0L
  repeat{
    it <- it+1L; st <- vstring(x,F,e)
    v <- which(.C("kuiper", n, F-st$S, 19L, double(19))[[4]] > b+1e-8)
    if(length(v)){ order <- c(order,v[1]); base <- b[[v[1]]]/2; e[e>0] <- base; next }
    if(is.null(first)) first <- list(base=base, st=st)
    if(!localsq) break
    fl <- .C("flags", n, st$S, K, L, integer(n), 0L, 0L)
    if(it==length(order)) { cl <- fl[[6]]; gp <- fl[[7]] }         # flags at the first global tube
    f <- fl[[5]]==1; if(!any(f)) break
    e[f] <- e[f]*factor; ever <- ever|f
    if(it>=maxit) return(NULL)
  }
  u <- which(ever); sites <- if(length(u)) 1L+sum(diff(u)>50) else 0L
  c(heights(st,x,F), list(st=st, eps=e, base=base, order=order, first=first, it=it, squeezed=length(u), sites=sites, where=u, clusters=cl, gaps=gp, F=F, x=x)) }
fixed <- function(x, eps){ x <- sort(x); n <- length(x); F <- seq(0,1,length.out=n); e <- rep_len(eps,n); e[c(1,n)] <- 0
  heights(vstring(x,F,e),x,F) }
