# From oracle/. Each stage receives a separate stream per density.
source("../splines/sim/audit_lib.R")
args <- commandArgs(TRUE)
out <- file(args[1], "wb")
emit <- function(x) writeBin(as.double(x),out,endian="little")
nodes <- readBin(args[2], "double", 100000, endian="little")
for (i in seq_along(catalog$unit)) {
  law <- catalog$unit[[i]]
  emit(law$norm2)
  for (g in c(12,32,64)) emit(law$cdf((0:g)/g))
  if (i==1) emit(1 + .15*cos(2*pi*nodes))
  else if (i==2) emit(1 + .7*cos(8*pi*nodes))
  else emit(law$pdf(nodes))
  set.seed(7824100+i)
  for (r in 1:200) emit(law$draw(512)[1:500])
  for (stage in 1:2) {
    set.seed(8244100 + 100*stage + i)
    for (r in seq_len(c(500,1000)[stage])) emit(law$draw(500))
  }
}
close(out)
