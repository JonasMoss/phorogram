# The 16 densities of SPEC.md: a density on the line, up to a factor, and the window that is mapped to [0,1].
mix <- function(w,m,s) function(x) rowSums(mapply(function(w,m,s) w*dnorm(x,m,s),w,m,s))
laws <- list(
  # A. Structure in the interior
  `1`=list("skewed unimodal",mix(c(1,1,3)/5,c(0,1/2,13/12),c(1,2/3,5/9)),-2,2.5),
  `2`=list("strongly skewed",mix(rep(1/8,8),3*((2/3)^(0:7)-1),(2/3)^(0:7)),-3,1.8),
  `3`=list("kurtotic unimodal",mix(c(2,1)/3,c(0,0),c(1,1/10)),-2.5,2.5),
  `4`=list("separated bimodal",mix(c(1,1)/2,c(-1.5,1.5),c(.5,.5)),-2.7,2.7),
  `5`=list("skewed bimodal",mix(c(3,1)/4,c(0,1.5),c(1,1/3)),-2.5,2.5),
  `6`=list("claw",mix(c(.5,rep(.1,5)),c(0,(0:4)/2-1),c(1,rep(.1,5))),-2.3,2.3),
  `7`=list("smooth comb",mix(2^(5:0)/63,c(-31,17,41,53,59,62)/21,2^(5:0)/63),-2.7,3),
  `8`=list("triangle",function(x) 1-abs(x),-1,1),
  # B. Steep at an end, or with a peak close to it
  `9`=list("Rayleigh",function(x) x*exp(-x^2/2),0,3.3),
  `10`=list("gamma(2,1)",function(x) x*exp(-x),0,7.4),
  `11`=list("Beta(1,10)",function(x) (1-x)^9,0,1),
  `12`=list("logit-normal",function(x) ifelse(x<=0|x>=1,0,exp(-(qlogis(x)+1.5)^2/2/1.7^2)/(x*(1-x))),0,1),
  `13`=list("lognormal",function(x) ifelse(x<=0,0,exp(-log(x)^2/2)/x),0,13),
  `14`=list("beta prime(1,3)",function(x) (1+x)^-4,0,4.8),
  `15`=list("valley",mix(c(1,1)/2,c(-1.5,1.5),c(.5,.5)),-1.1,1.1),
  `16`=list("cut Gumbel",function(x) exp(-x-exp(-x)),.5,5.5))
law <- function(k) {l <- laws[[as.character(k)]]; function(t) l[[2]](l[[3]]+t*(l[[4]]-l[[3]]))}
