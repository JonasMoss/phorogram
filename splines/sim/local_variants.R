source("sim/local_hist.R")
multipliers <- c(1,1.5,2,3,4)
families <- c("Count","Two","Shift","Blend","Moment","Corrected","Hybrid","All")
# Intensities in units of expected children per full base block, times 6^(1/3).
pilot_strength <- function(N,w=rep(1,length(N))){
 F <- N/w
 d <- (diff(F)/((w[-1]+w[-length(w)])/2))^2
 s <- F[-1]+F[-length(F)]
 (2*(c(0,d)+c(d,0))/pmax(1,c(0,s)+c(s,0)))^(1/3)
}
subgrid <- function(t,a){
 k <- child_count((a*diff(t))^3/2)
 c(t[1],rep(t[-length(t)],k)+sequence(k)*rep(diff(t)/k,k))
}
local_grids <- function(x,b){
 u <- seq.int(0,b)
 v <- c(0,seq(.5,b-.5),b)
 j <- pmin(2*b-1,floor(2*b*x))
 H <- tabulate(j+1,2*b)
 odd <- seq.int(1,2*b,2)
 N <- H[odd]+H[odd+1]
 S <- c(H[1],H[odd[-1]-1]+H[odd[-1]],H[2*b])
 A <- pilot_strength(N)
 B <- 2*pilot_strength(H)
 fine <- (B[odd]+B[odd+1])/2
 C <- pilot_strength(S,diff(v))
 shifted <- (C[-1]+C[-length(C)])/2
 # Sum centered coordinates in each block.
 idx <- floor(j/2)
 D <- numeric(b)
 tmp <- rowsum(b*x-idx-.5,idx,reorder=FALSE)
 D[as.numeric(rownames(tmp))+1] <- 12*tmp[,1]
 M <- D^2/pmax(1,N)
 W <- pmax(0,M-12)^(1/3)
 strengths <- list(A,(A+fine)/2,C,(A+shifted)/2,M^(1/3),W,(A+W)/2,(A+fine+shifted+W)/4)
 names(strengths) <- families
 lapply(names(strengths),function(nm){
    t <- subgrid(if(nm=="Shift") v else u,strengths[[nm]])/b
    t[length(t)] <- 1
    t
 }) |> setNames(families)
}
