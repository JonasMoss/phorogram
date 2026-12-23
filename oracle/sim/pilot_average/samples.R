# Run from oracle/ via experiment.py. Independent of the pilot-ranking study.
source("../splines/sim/audit_lib.R")
folder <- commandArgs(TRUE)[1]
laws <- catalog$unit
laws$Flat <- list(draw=runif, cdf=identity, norm2=1)
laws$Shift <- list(draw=function(n) (laws$Waves$draw(n)+1/16) %% 1,
                   cdf=function(u) u+.7*(1-cos(8*pi*u))/(8*pi), norm2=laws$Waves$norm2)
laws$Linear <- list(draw=function(n) sqrt(.25+2*runif(n))-.5,
                    cdf=function(u) (u+u^2)/2, norm2=13/12)
for (j in 1:3) {
  n <- c(500,128,2000)[j]
  reps <- c(5000,1000,1000)[j]
  for (i in seq_along(laws)) {
    law <- laws[[i]]
    set.seed(3429800+100*j+i)
    f <- file(file.path(folder, paste0(names(laws)[i],n)), "wb")
    emit <- function(x) writeBin(as.double(x), f, endian="little")
    emit(c(law$norm2, law$cdf((0:32)/32)))
    for (r in seq_len(reps)) emit(law$draw(n))
    close(f)
  }
}
