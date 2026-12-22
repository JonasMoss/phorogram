# Dyadic endpoint powers for f = x^a (1-x)^b times a smooth positive ratio.
# No beta fit to the interior. Supply a compact range above -1/2.
edge_contrast <- function(s){
  stopifnot(length(s)==1L,s %in% 1:3)
  switch(as.integer(s),1,c(-1,2),c(1,-6,8)/3)
}

edge_from_counts <- function(counts,n,s,limits){
  # Rows are counts out to 1, 1/2, 1/4, ... . Columns are draws.
  stopifnot(length(limits)==2L,limits[1]>-.5,limits[2]>limits[1],n>=3L)
  counts <- as.matrix(counts)
  w <- edge_contrast(s)
  J <- nrow(counts)-s
  H <- 2^(-(0:(J-1L)))
  pass <- counts[seq_len(J),,drop=FALSE]*H^(2*s) >= log(n)
  pick <- colSums(pass)
  stopifnot(all(pick>=1L))
  get <- function(j) pmax(1,counts[cbind(pick+j,seq_len(ncol(counts)))])
  estimate <- numeric(ncol(counts))
  for(k in seq_len(s))estimate <- estimate+w[k]*(log2(get(k-1L)/get(k))-1)
  list(exponent=pmin(limits[2],pmax(limits[1],estimate)),width=H[pick])
}

edge_exponents <- function(x,s,limits){
  n <- length(x)
  stopifnot(n>=3L,all(is.finite(x)),all(x>=0 & x<=1))
  H <- 2^(-(0:(ceiling(log2(n))+s)))
  # Nested counts in one pass per end.
  side <- function(d){
    j <- findInterval(-d,-H)
    counts <- rev(cumsum(rev(tabulate(j,length(H)))))
    edge_from_counts(counts,n,s,limits)
  }
  list(left=side(x),right=side(1-x))
}
