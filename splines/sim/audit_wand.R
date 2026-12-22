source("sim/audit_lib.R")
d <- read.csv("sim/audit/runs.csv")
out <- list()
for(i in 1:72){
 z <- d[(i-1)*120+seq_len(120),]
 n <- z$n[1]
 s <- z$s[1]
 law <- catalog[[s]][[z$id[1]]]
 set.seed(572341+i)
 a <- replicate(nrow(z),{
  x <- law$draw(n)
  ise <- function(w){
    if(s=="unit")return(hist_ise(hist_fit(x,grid(max(1,round(1/w)))),law))
    b <- sparse_cells(x,w)
    b$width <- w
    b$height <- b$count/(n*w)
    reg_loss(b,law)
  }
  G <- 401L
  repeat{
    warn <- FALSE
    w <- withCallingHandlers(KernSmooth::dpih(x,gridsize=G),warning=function(e){
      if(!grepl("grid too coarse",conditionMessage(e)))stop(conditionMessage(e))
      warn <<- TRUE
      invokeRestart("muffleWarning")
    })
    if(G==401)default <- ise(w)
    if(!warn || G>=25601L)break
    G <- 2L*G-1L
  }
  c(default,ise(w),G,warn)
 })
 stopifnot(max(abs(z$Wand-a[1,]))<1e-9)
 out[[i]] <- data.frame(z[1,1:3],warned=sum(a[3,]>401),unresolved=sum(a[4,]),maxGrid=max(a[3,]),
     orig=mean(z$Fancy)/mean(z$Wand),retry=mean(z$Fancy)/mean(a[2,]))
}
tab <- do.call(rbind,out)
print(colSums(tab[c("warned","unresolved")]))
print(aggregate(cbind(orig,retry)~s,tab,function(x)exp(mean(log(x)))))
print(subset(tab,abs(orig-retry)>.01))
write.csv(tab,"sim/audit/wand.csv",row.names=FALSE)
