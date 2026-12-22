source("sim/edge_exponents.R")
source("sim/edge_joint.R")
# Positive mixtures of beta laws with known endpoint powers.
edge_law <- function(A,B,w=1){
  stopifnot(length(A)==length(B),length(A)==length(w),min(A,B)>.5)
  w <- w/sum(w)
  a <- min(A)-1
  b <- min(B)-1
  c <- w/beta(A,B)
  list(power=c(a,b),
       co=c(sum(c[A==min(A)]),sum(c[B==min(B)])),
       draw=function(n){
         j <- sample.int(length(A),n,replace=TRUE,prob=w)
         rbeta(n,A[j],B[j])
       },
       truth=function(rule){
         drop(exp(outer(log(rule$x),A-1)+outer(log(rule$y),B-1))%*%c)
       })
}
edge_laws <- list(
  Uniform=edge_law(1,1),
  Bump=edge_law(c(1,2),c(1,2),c(.5,.5)),
  Pole=edge_law(c(.7,1.7),c(1,1),c(1/.7,2/1.7)),
  TwinPoles=edge_law(.65,.75),
  Beta=edge_law(3,2),
  Mixed=edge_law(c(.75,1.75),c(2,2),c(.5,.5)),
  Peaks=edge_law(c(1,5,13),c(1,13,5),c(.2,.4,.4)),
  Shoulder=edge_law(c(1,2,10),c(1,20,2),c(.1,.63,.27))
)

# Integrate squared error. Correct the two endpoint-cell quadrature
# errors of each leading power analytically, including the cross term.
edge_loss <- function(fit,law,rule,true=law$truth(rule),check=FALSE){
  stopifnot(rule$m==fit$m)
  A <- fit$power
  B <- law$power
  c <- fit$co[c(1,fit$m+1)]
  v <- drop(rule$B%*%fit$co)
  if(fit$logfit){
    c <- exp(c)
    v <- exp(v)
  }
  y <- v*exp(drop(rule$X[,1:2]%*%A))
  if(check)stopifnot(abs(sum(rule$w*y)-1)<1e-6)
  ans <- sum(rule$w*(y-true)^2)
  for(i in 1:2){
    ix <- rule$j==c(1,fit$m)[i]
    p <- c(2*A[i],2*B[i],A[i]+B[i])
    delta <- (1/fit$m)^(p+1)/(p+1)-drop(crossprod(rule$w[ix],exp(outer(rule$X[ix,i],p))))
    ans <- ans+sum(delta*c(c[i]^2,law$co[i]^2,-2*c[i]*law$co[i]))
  }
  stopifnot(is.finite(ans),ans>=-1e-9)
  max(0,ans)
}
edge_trial <- function(x,law,rules,verify=FALSE){
  n <- length(x)
  limits <- c(-.49,4)
  rule <- rules[[1]]
  m <- rule$m
  pilot <- edge_exponents(x,2,limits)
  local <- ep_local(x,limits,pilot)
  stats <- ep_stats(x,m)
  global <- ep_global(x,m,limits,rule,stats)
  fine <- ep_global(x,2*m,limits,rules[[2]],ep_stats(x,2*m))
  mu <- mean(x)
  ab <- (mu*(1-mu)/mean((x-mu)^2)-1)*c(mu,1-mu)-1
  exps <- rbind(Plain=c(0,0),Known=law$power,Moments=pmin(limits[2],pmax(limits[1],ab)),
                Count=c(pilot$left$exponent,pilot$right$exponent),
                Local=local$power,Global=global$power,Fine=fine$power)
  fits <- lapply(seq_len(nrow(exps)),function(i)ep_weighted(x,exps[i,],m,rule,stats))
  names(fits) <- rownames(exps)
  fits$Joint <- global
  fits$JointFine <- fine
  for(j in c("Plain","Known","Count","Local")){
    fits[[paste0("Log",j)]] <- ep_global(x,m,limits,rule,stats,fixed=exps[j,])
  }
  errors <- vapply(fits,function(f){
    r <- rules[[if(f$m==m)1 else 2]]
    err <- edge_loss(f,law,r,r$true,check=TRUE)
    if(verify){
      b <- ep_rule(f$m,72)
      err2 <- edge_loss(f,law,b,check=TRUE)
      stopifnot(abs(err-err2)<1e-6*(1+err))
    }
    err
  },0)
  c(errors,setNames(exps[,1],paste0(rownames(exps),"A")),
    setNames(exps[,2],paste0(rownames(exps),"B")),
    left=unname(local$left["r"]),right=unname(local$right["r"]),
    fallback=unname(local$left["fallback"]+local$right["fallback"]),
    kkt=global$kkt,kkt2=fine$kkt,kktfixed=max(vapply(tail(fits,4),function(z)z$kkt,0)))
}
edge_batch <- function(k,n,reps=100){
  law <- edge_laws[[k]]
  m <- max(2,round(n^.2))
  rules <- lapply(c(m,2*m),function(m){
    r <- ep_rule(m)
    r$true <- law$truth(r)
    r
  })
  set.seed(310013+k*100000+n)
  rows <- lapply(seq_len(reps),function(i)edge_trial(law$draw(n),law,rules,i==1))
  data.frame(law=names(edge_laws)[k],n=n,rep=seq_len(reps),m=m,do.call(rbind,rows))
}
