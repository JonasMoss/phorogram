# Experimental location-scale equivariant version. Source boundary.R and
# fancy_unbounded.R first. The half-line retains its known origin.
fancy_affine <- function(x,support=c("real","positive")){
  support <- match.arg(support)
  stopifnot(is.numeric(x),all(is.finite(x)),length(x)>=3L)
  unit <- 4*IQR(x)
  if(!is.finite(unit) || unit<=0)
    stop("The automatic rule needs a positive, finite IQR. Supply a unit to fancy_unbounded().")
  center <- if(support=="real") median(x) else 0
  f <- fancy_unbounded(x,support,unit=unit,center=center)
  if(any(!is.finite(f$breaks)) || any(diff(f$breaks)<=0) ||
     any(!is.finite(c(f$y,f$tail_y))))
    stop("Rescale or recenter the data to represent the bins in floating point.")
  f
}
