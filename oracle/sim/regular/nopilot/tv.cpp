// taut string: min 1/2 sum (y-x)^2 + lam sum |dx|  (Condat 2013 direct algorithm)
extern "C" void tv(const double*y,double*x,int N,double lam){
 int k=0,k0=0,km=0,kp=0; double umin=lam,umax=-lam,vmin=y[0]-lam,vmax=y[0]+lam;
 for(;;){ while(k==N-1){ if(umin<0){do x[k0++]=vmin;while(k0<=km); vmin=y[km=k=k0]; umax=vmin+(umin=lam)-vmax;}
   else if(umax>0){do x[k0++]=vmax;while(k0<=kp); vmax=y[kp=k=k0]; umin=vmax+(umax=-lam)-vmin;}
   else{vmin+=umin/(k-k0+1); do x[k0++]=vmin;while(k0<=k); return;} }
  if((umin+=y[k+1]-vmin)<-lam){do x[k0++]=vmin;while(k0<=km); vmax=(vmin=y[kp=km=k=k0])+2*lam; umin=lam;umax=-lam;}
  else if((umax+=y[k+1]-vmax)>lam){do x[k0++]=vmax;while(k0<=kp); vmin=(vmax=y[kp=km=k=k0])-2*lam; umin=lam;umax=-lam;}
  else{k++; if(umin>=lam){vmin+=(umin-lam)/((km=k)-k0+1);umin=lam;} if(umax<=-lam){vmax+=(umax+lam)/((kp=k)-k0+1);umax=-lam;}} } }
