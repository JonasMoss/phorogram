# Independent replication selected after the six-density comparison.
source("../splines/sim/audit_lib.R")
args <- commandArgs(TRUE)
out <- file(args[1], "wb")
emit <- function(x) writeBin(as.double(x),out,endian="little")
nodes <- readBin(args[2], "double", 100000, endian="little")
law <- catalog$unit$Bowl
emit(law$norm2)
emit(law$cdf((0:32)/32))
emit(law$pdf(nodes))
set.seed(9051471)
for (r in seq_len(20000)) emit(law$draw(500))
close(out)
