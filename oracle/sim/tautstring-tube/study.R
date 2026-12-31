# What tube does pmden choose, and what does it cost? Run from the root of the repository, one core:
#   Rscript oracle/sim/tautstring-tube/study.R 1e3 400; same with 1e4 200; 1e5 40; 1e6 4   (about a minute each)
# Writes study-<n>.csv, one row per sample. table.R makes the tables.
source("oracle/sim/tautstring-tube/tube.R"); source("oracle/sim/tautstring-tube/laws.R")
a <- as.numeric(commandArgs(TRUE)); n <- a[1]; R <- a[2]; out <- NULL
for(nm in names(laws)) for(r in seq_len(R)){
  law <- laws[[nm]]; set.seed(88000000+r+1e5*match(nm,names(laws))+7*log10(n)); x <- law$draw(n)
  p <- pmden_tube(x); if(is.null(p)){ out <- rbind(out, data.frame(n,law=nm,r,first=NA,base=NA,order=NA,resets=NA,sites=NA,squeezed=NA,clusters=NA,gaps=NA,it=NA,mineps=NA,L.fixed=NA,L.first=NA,L.base=NA,L.pmden=NA,L.share=NA)); next }
  one <- heights(p$first$st,p$x,p$F); f <- fixed(x,1/sqrt(n)); b <- fixed(x,p$base)
  out <- rbind(out, data.frame(n, law=nm, r, first=p$first$base*sqrt(n), base=p$base*sqrt(n), order=max(p$order), resets=length(p$order)-match(TRUE,c(.5,bounds(n)[p$order]/2)==p$first$base),
    sites=p$sites, squeezed=p$squeezed, clusters=p$clusters, gaps=p$gaps, it=p$it, mineps=min(p$eps[2:(n-1)])*n,
    L.fixed=loss(f$t,f$h,law), L.first=loss(one$t,one$h,law), L.base=loss(b$t,b$h,law), L.pmden=loss(p$t,p$g,law), L.share=loss(p$t,p$h,law)))
}
i <- sapply(out,is.numeric); out[i] <- signif(out[i],6)
write.csv(out, sprintf("oracle/sim/tautstring-tube/study-%g.csv",log10(n)), row.names=FALSE)
