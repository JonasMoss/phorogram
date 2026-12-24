# The 16 densities of SPEC.md: a density on the line, up to a factor, and the window that is mapped to [0,1].
mix <- function(w,m,s) function(x) rowSums(mapply(function(w,m,s) w*dnorm(x,m,s),w,m,s))
laws <- list(
  # A. Narrow peaks and several modes
  `1`=list("outlier",mix(c(.1,.9),c(0,0),c(1,.1)),-1.7,1.7),
  `2`=list("trimodal",mix(c(.45,.45,.1),c(-1.2,1.2,0),c(.6,.6,.25)),-2.6,2.6),
  `3`=list("asymmetric claw",mix(c(.5,2^(1-(-2:2))/31),c(0,(-2:2)+.5),c(1,2^(2:-2)/10)),-2.4,2.8),
  `4`=list("discrete comb",mix(c(2,2,2,1/3,1/3,1/3)/7,c(-15,-3,9,16,18,20)/7,c(2,2,2,1/3,1/3,1/3)/7),-2.8,3),
  `5`=list("Student t, 3 df",function(x) (1+x^2/3)^-2,-5.1,5.1),
  `6`=list("Student t, 2 df",function(x) (1+x^2/2)^-1.5,-8.2,8.2),
  `7`=list("spike on a hill",mix(c(.85,.15),c(.6,.2),c(.2,.015)),0,1),
  `8`=list("narrow and wide",mix(c(.5,.5),c(.25,.65),c(.02,.1)),0,1),
  # B. Steep at an end, a peak close to it, or structure up to the ends
  `9`=list("lognormal, sd 1/2",function(x) ifelse(x<=0,0,exp(-2*log(x)^2)/x),0,3.6),
  `10`=list("inverse gamma(2,1)",function(x) ifelse(x<=0,0,exp(-1/x)/x^3),0,9.8),
  `11`=list("beta prime(2,3)",function(x) x*(1+x)^-5,0,8.2),
  `12`=list("two exponentials",function(x) 10*exp(-20*x)+exp(-2*x),0,1),
  `13`=list("both ends",function(x) exp(-10*x)+exp(-10*(1-x)),0,1),
  `14`=list("peak at 0.1",function(x) pmin(x/.1,(1-x)/.9),0,1),
  `15`=list("bump near an end",function(x) .6+.4*dbeta(x,3,30),0,1),
  `16`=list("chirp",function(x) 1+.7*sin(6*pi*x^2),0,1))
law <- function(k) {l <- laws[[as.character(k)]]; function(t) l[[2]](l[[3]]+t*(l[[4]]-l[[3]]))}
