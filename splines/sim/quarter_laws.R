newlaws <- list(Normal=list(draw=rnorm,cdf=pnorm,norm2=1/(2*sqrt(pi))),
   Unequal=gauss_mix(c(.4,.6),c(-2,2),c(.35,.8)),
   Satellite=gauss_mix(c(.85,.15),c(0,3),c(1,.13)),
   OffCentre=gauss_mix(c(.75,.25),c(0,.87),c(1,.12)),
   Mild=gauss_mix(c(.5,.5),c(-1.4,1.4),c(1,1)),
   Trimodal=gauss_mix(c(.3,.3,.4),c(-4,0,3),c(.5,.6,.5)))
