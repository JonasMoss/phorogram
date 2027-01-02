# Numbers in the note oracle/notes/taut-string-tube.md, section 7.
# Rscript oracle/sim/tautstring-tube/table.R : means of the study, losses in units of J n^(-2/3) (limit 0.664).
source("oracle/sim/tautstring-tube/laws.R"); options(width=200)
z <- do.call(rbind, lapply(Sys.glob("oracle/sim/tautstring-tube/study-*.csv"), read.csv))
z$J <- sapply(as.character(z$law), function(l) if(l=="uniform") 1 else laws[[l]]$J)
f <- function(d) if(nrow(d)){ s <- d$n[1]^(2/3)/d$J[1]; m <- function(v) mean(v,na.rm=TRUE); L <- grep("^L",names(d),value=TRUE)
  data.frame(law=d$law[1], n=d$n[1], reps=nrow(d), first=m(d$first), base=m(d$base), minbase=min(d$base,na.rm=TRUE), order=m(d$order), resets=m(d$resets), sites=m(d$sites), squeezed=m(d$squeezed), flags=m(d$clusters+d$gaps), it=m(d$it),
    mineps=median(d$mineps,na.rm=TRUE), as.list(round(s*sapply(d[L],m),3)), se=round(s*sd(d$L.pmden-d$L.first,na.rm=TRUE)/sqrt(nrow(d)),3)) }
o <- do.call(rbind, lapply(split(z, list(z$n,factor(z$law,names(laws)))), f)); rownames(o) <- NULL; print(o, digits=3, row.names=FALSE)
write.csv(o,"oracle/sim/tautstring-tube/table.csv",row.names=FALSE)
