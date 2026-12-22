# Source sim/methods.R first. Kogure (1989), p.244, unbiased display.
kogure_scores <- function(x,B,U){
 n <- length(x)
 counts <- function(m) tabulate(findInterval(x,(0:m)/m,left.open=TRUE,all.inside=TRUE),m)
 N <- counts(B)
 matrix(vapply(seq_len(U),function(k){
   S <- colSums(matrix(as.double(counts(B*k))^2,k,B))
   k*(2*n*N-(n+1)*S)
 },numeric(B)),B,U)
}
kogure_fit <- function(x,scores,U=ncol(scores)){
 B <- nrow(scores)
 k <- max.col(-scores[,seq_len(U),drop=FALSE],ties.method="first")
 i <- rep(seq_len(B)-1L,k)
 t <- c(0,(i*rep(k,k)+sequence(k))/(B*rep(k,k)))
 hist_fit(x,t)
}
kogure_hist <- function(x,cw=1,cu=1){
 n <- length(x)
 kogure_fit(x,kogure_scores(x,max(1,round(n^.2/cw)),max(1,ceiling(cu*n^(8/45)))))
}
