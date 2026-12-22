# Run from project root. Unit interval, left-closed bins (include 1 at end).
tree <- function(x,depth=8){
  p <- 1
  for(d in seq_len(depth)){
    k <- 2^d
    a <- tabulate(pmin(k,1+floor(x*k)),k)+d^2
    p <- rep(p,each=2)*a/rep(colSums(matrix(a,2)),each=2)
  }
  p
}

# Rank-24 cosine GP, midpoint quadrature for the normalization integral.
# Laplace posterior in whitened coordinates, spherical-radial cubature.
gp <- function(x,K=24,M=1024,ell=.08){
  j <- seq_len(K)
  basis <- function(t) sweep(cos(pi*outer(t,j)),2,
                             .8*exp(-(pi*j*ell)^2/4),"*")
  B <- basis((seq_len(M)-.5)/M)
  s <- colSums(basis(x))
  z <- numeric(K)
  for(it in 1:60){
    u <- drop(B%*%z)
    p <- exp(u)/sum(exp(u))
    mu <- drop(crossprod(B,p))
    H <- diag(K)+length(x)*(crossprod(B,p*B)-tcrossprod(mu))
    step <- solve(H,s-z-length(x)*mu)
    if(max(abs(step))<1e-9) break
    objective <- function(v) sum(v*s)-sum(v^2)/2-length(x)*log(sum(exp(B%*%v)))
    while(objective(z+step)<objective(z)-1e-11) step <- step/2
    z <- z+step
  }
  stopifnot(it<60)
  A <- sqrt(K)*solve(chol(H))
  q <- exp(B%*%(z+cbind(A,-A)))
  rowMeans(sweep(q,2,colSums(q),"/"))
}

# Shortest path, no cost per knot. Prefer fewer bins in numerical ties.
honest <- function(x,p,G){
  stopifnot(all(x>=0 & x<=1),abs(sum(p)-1)<1e-9)
  t <- (0:G)/G
  F <- approx((0:length(p))/length(p),c(0,cumsum(p)),t)$y
  N <- findInterval(t,sort(x),left.open=TRUE)
  N[G+1] <- length(x)
  D <- m <- prev <- numeric(G+1)
  for(j in 2:(G+1)){
    i <- seq_len(j-1)
    r <- (N[j]-N[i])/length(x)
    cost <- D[i]+r*(r-2*(F[j]-F[i]))/(t[j]-t[i])
    a <- which(cost<=min(cost)+1e-13)
    b <- a[which.min(m[a])]
    D[j] <- cost[b]
    m[j] <- m[b]+1
    prev[j] <- b
  }
  ids <- G+1
  while(ids[1]>1) ids <- c(prev[ids[1]],ids)
  cuts <- t[ids]
  counts <- diff(N[ids])
  stopifnot(all(counts==hist(x,cuts,right=FALSE,plot=FALSE,fuzz=0)$counts))
  list(t=cuts,h=counts/length(x)/diff(cuts),counts=counts,score=D[G+1])
}

demo <- function(){
  set.seed(42)
  n <- 400
  mix <- runif(n)<.6
  samples <- list(Bimodal=rbeta(n,ifelse(mix,5,25),ifelse(mix,14,9)),
                  Uniform=runif(n))
  pdfs <- list(function(t) .6*dbeta(t,5,14)+.4*dbeta(t,25,9),function(t) 1+0*t)
  cdfs <- list(function(t) .6*pbeta(t,5,14)+.4*pbeta(t,25,9),identity)
  grids <- 2^(5:11)
  out <- list()
  png("sim/bayes_bins.png",1560,1040,res=160)
  on.exit(dev.off())
  par(mfrow=c(2,2),mar=c(2.4,2.6,2.8,.9),las=1,bty="n",xaxs="i",
      col.axis="#566575",col.main="#17324b",mgp=c(1.6,.45,0),tcl=-.2)
  for(i in 1:2){
    x <- samples[[i]]
    targets <- list("Logistic GP"=gp(x),"Polya tree"=tree(x))
    for(model in names(targets)){
      p <- targets[[model]]
      last <- Inf
      for(G in grids){
        a <- honest(x,p,G)
        stopifnot(a$score<=last+1e-10)
        last <- a$score
        ise <- integrate(function(t) pdfs[[i]](t)^2,0,1)$value+
          sum(a$h^2*diff(a$t)-2*a$h*diff(cdfs[[i]](a$t)))
        out[[length(out)+1]] <- data.frame(sample=names(samples)[i],model,G,
          bins=length(a$h),singletons=sum(a$counts==1),ISE=ise)
      }
      plot(0,type="n",xlim=c(0,1),ylim=c(0,max(if(i==1) 3.4 else 1.6,a$h,p*length(p))*1.08),
           xlab="",ylab="",main=sprintf("%s   /   %s   /   %d bins",names(samples)[i],model,length(a$h)),cex.main=.94)
      rect(head(a$t,-1),0,tail(a$t,-1),a$h,col="#b3deda",border="white")
      lines(a$t,c(a$h,tail(a$h,1)),type="s",col="#06776e",lwd=1.5)
      lines((0:length(p))/length(p),c(p,tail(p,1))*length(p),type="s",col="#cd5424",lwd=1.6)
      u <- (0:1000)/1000
      lines(u,pdfs[[i]](u),lty=2,lwd=2,col="#172b44")
    }
  }
  res <- do.call(rbind,out)
  write.csv(res,"sim/bayes_bins.csv",row.names=FALSE)
  png("sim/bayes_grid.png",1480,490,res=150)
  par(mfrow=c(1,2),mar=c(3.7,3.4,2,.7),mgp=c(2,.55,0),bty="l",col.main="#17324b")
  for(s in names(samples)){
    plot(1:7,rep(0,7),type="n",xaxt="n",ylim=c(0,70),main=s,
         xlab="Candidate grid intervals",ylab="Selected bins")
    axis(1,1:7,grids,cex.axis=.8)
    abline(h=seq(10,70,10),col="#edf0f3")
    cols <- c("#06776e","#cd5424")
    for(j in 1:2) lines(1:7,res$bins[res$sample==s & res$model==names(targets)[j]],
                         type="o",pch=14+j,col=cols[j],lwd=2)
    legend("topleft",names(targets),col=cols,pch=15:16,bty="n",cex=.8)
  }
  dev.off()
}
if(sys.nframe()==0) demo()

