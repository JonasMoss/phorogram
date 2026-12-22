source("sim/edge_joint_study.R")
pop <- do.call(rbind,lapply(c(4,8,16,32,64),function(m){
  rule <- ep_rule(m)
  do.call(rbind,lapply(names(edge_laws),function(name){
    law <- edge_laws[[name]]
    mass <- law$truth(rule)*rule$w
    stopifnot(abs(sum(mass)-1)<1e-8)
    moments <- drop(crossprod(mass,rule$X))
    fit <- ep_global_moments(moments,1,rule,pseudo=0)
    stopifnot(fit$kkt<1e-7)
    data.frame(law=name,m=m,trueA=law$power[1],trueB=law$power[2],
      a=fit$power[1],b=fit$power[2],ISE=edge_loss(fit,law,rule))
  }))
}))
write.csv(pop,"sim/edge_joint_population.csv",row.names=FALSE)
print(subset(pop,law %in% c("Bump","Peaks","Shoulder","TwinPoles")))
