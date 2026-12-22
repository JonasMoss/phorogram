d <- read.csv("sim/quarter/risk_pairs.csv")
png("sim/quarter/risk.png",width=1510,height=1030,res=150)
par(mar=rep(0,4),xaxs="i",yaxs="i",family="sans")
plot.new()
plot.window(xlim=c(0,100),ylim=c(0,70))
ink <- "#173247"
muted <- "#4B6473"
label <- function(x,y,s,cex=.83,col=ink,font=1,adj=0)
  text(x,y,s,adj=c(adj,.5),cex=cex,col=col,font=font)
label(3,66.8,"What happens when the pilot uses the 11/4 cutoff?",1.34,font=2)
label(3,63.6,"Each cell shows the change in mean integrated squared error relative to the binomial scan.",.94,muted)
label(3,60.4,"Lower error",.84,"#00655B",2)
label(17,60.4,"Higher error",.84,"#A33715",2)
label(34,60.4,"Same samples and local refinement for both methods",.82,muted)
ramp <- colorRamp(c("#008274","#EAF6F2","#F3F5F6","#FEF0E3","#C6431D"))
section <- function(x,y,title,suite,ids,labs=ids){
  z <- subset(d,group==suite & id %in% ids)
  ns <- sort(unique(z$n))
  label(x,y,title,.95,font=2)
  start <- x+15.2
  colx <- start+7.4*(seq_along(ns)-.5)
  label(colx,y,format(ns,big.mark=",",trim=TRUE),.8,muted,2,.5)
  for(i in seq_along(ids)){
    cy <- y-i*2.43
    label(x,cy,labs[i],.79)
    q <- subset(z,id==ids[i])
    pct <- 100*(q$ratio[match(ns,q$n)]-1)
    t <- pmin(1,abs(pct)/55)
    shade <- ramp(.5+sign(pct)*(.24+.26*t))
    shade[abs(pct)<.5,] <- ramp(.5)
    rect(colx-3.59,cy-1.14,colx+3.59,cy+1.14,col=rgb(shade,maxColorValue=255),border=NA)
    label(colx,cy,ifelse(abs(pct)<.5,"0%",sprintf("%+.0f%%",pct)),.77,
          ifelse(t>.76,"white",ink),2,.5)
  }
}
section(3,56.6,"Unit interval","audit",c("Gentle","Waves","Ramp","Bowl","Peak","Modes"))
section(3,38.8,"Half-line","audit",c("Gamma2","Gamma5","Gamma100","HalfNormal","Lognormal","Lomax"),
        c("Gamma 2","Gamma 5","Gamma 100","Half-normal","Lognormal","Lomax"))
section(3,21,"Real line","audit",c("Student3","Logistic","Separated","Shoulder","Spike","Outliers"))
section(53,56.6,"Extra checks","extra",c("Normal","Mild","Unequal","Trimodal","Satellite","OffCentre"))
section(53,38.8,"Cosine cycles","waves",paste0("cos",c(0,1,4,9,10,11,19,20,21)),c("Uniform",1,4,9,10,11,19,20,21))
label(53,12,"Main catalogue",.91,font=2)
label(53,9.2,"6 wins in 72 settings",.9)
label(53,6.4,"30.2% higher error by geometric mean ratio",.79)
label(3,2.5,"Columns give sample size. Each setting uses 120 paired draws on the left and 200 on the right. Values round to whole percentages.",.74,muted)
dev.off()
