# Run by pilots.mjs from oracle/. Reuse the actual benchmark RNG and CDFs.
source("../splines/sim/audit_lib.R")
out <- file(commandArgs(TRUE)[1], "wb")
emit <- function(x) writeBin(as.double(x),out,endian="little")
draw <- function(law,seed,n){
  set.seed(seed)
  emit(law$norm2)
  for(g in c(12,32)) emit(law$cdf((0:g)/g))
  for(rep in 1:200) emit(law$draw(n))
}
for(i in seq_along(catalog$unit)) draw(catalog$unit[[i]],7824100+i,512)
draw(catalog$unit$Waves,4126893,512)
draw(catalog$unit$Waves,81732,8000)
close(out)
