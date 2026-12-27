#include<bits/stdc++.h>
using namespace std;
struct cell{double low,pr,m,p,vm,vu,mu,sig;};
struct action{double prob,cut,a,b,c; double value(double y)const{return (a*y+b)*y+c;}};
using row=vector<action>;
using dist=vector<pair<double,double>>;
vector<vector<cell>> cells;
vector<double> drifts;
dist normal;
double t,al,C,Q;
int n=40,rate=8;
vector<double> w;
pair<double,double> cont(double x,double sig){
 double val=0,bet=0;
 for(auto [g,p]:normal){
  double v=(x+sig*g)*rate+n;
  int i=clamp((int)floor(v),0,2*n-1);
  double s=w[i+1]-w[i];
  val+=p*(w[i]+s*(v-i)); bet+=p*s*rate;
 }
 return {val,bet};
}
vector<row> acts(double z,int s,double r,double g,double x0,double dx){
 vector<row> rows(cells.size());
 for(int j=0;j<cells.size();j++){
  double b=drifts[j],v=dx-s*sqrt(g)*b;
  for(auto [low,prob,m,p,vm,vu,mu,sig]:cells[j]){
   double x=x0+s*sqrt(g)*m+v*p,vx=g*vm+v*v*vu+2*s*v*sqrt(g)*mu,xu=(s*sqrt(g)*mu+v*vu)*g;
   sig=sqrt(r+g*sig*sig);
   vu*=g*g;
   p=r+g*p;
   double h=1+p,inv=1/h;
   auto [cost,beta]=cont(z-x,sig);
   double a=inv+vu*inv*inv/2, d=2*a*x-xu*inv+t*h;
   double f=a*x*x-xu*x*inv+(.5+C)*vx+C*((z-x)*(z-x)+p);
   f+=cost+t*(2*p*z-h*x-xu)-t*t*(h*h*h+(3+2*p+r+g)*vu)/12-al*h;
   auto fcrit = [&](double q,double loc){
      return (s*(2*C*z+t*(1+q)+beta-x*inv*(1-q)-(1+2*C)*loc)-sqrt(g)*low*(.5+C))/(1+inv*(1-q));
   };
   double first=fcrit(r,x0);
   double second=fcrit(r+g,x0+v);
   rows[j].push_back({prob,max(first,second),a-C,d,f});
  }
 }
 return rows;
}
dist choose(vector<row>const&r,double y,int s,double base){
 double best=0; dist ret,vec;
 for(auto &row:r){
   vec.clear();
   double mass=0,gain=0;
   for(auto a:row)if(s*y>=a.cut){
      double u=a.value(y);
      if(u>base){vec.push_back({u,a.prob});gain+=a.prob*(u-base);mass+=a.prob;}
   }
   if(gain>best){
     ret=vec;ret.push_back({base,1-mass});best=gain;
   }
 }
 if(ret.empty())ret.push_back({base,1});
 sort(ret.begin(),ret.end());
 return ret;
}
double comb(const dist& a,const dist& b){
 int j=0; double mass=0,v=0,tail=0;
 for(auto [y,p]:b)tail+=y*p;
 for(auto [x,r]:a){
  while(j<b.size() && b[j].first<=x){mass+=b[j].second;tail-=b[j].second*b[j].first;j++;}
  v+=r*(x*mass+tail);
 }
 return v;
}
dist combine(const dist& a,const dist& b){
 int j=0; double m=0,n=0;
 dist r;
 for(auto [x,p]:a){
   while(j<b.size() && b[j].first<x){r.push_back({b[j].first,b[j].second*m});n+=b[j++].second;}
   while(j<b.size() && b[j].first==x){r.push_back({b[j].first,b[j].second*m});n+=b[j++].second;}
   r.push_back({x,p*n}); m+=p;
 }
 while(j<b.size()){r.push_back({b[j].first,b[j].second*m});j++;}
 return r;
}
void step(){
 vector<double> out(2*n+1);
 double tail=cont(0,1).first;
 for(auto [z,pz]:normal){
   for(auto [g,pg]:normal){
   if(abs(g)>3.95 || abs(z)>3.95)continue;
   double mid=Q*z+sqrt(Q*(1-Q))*g;
   auto pos=acts(z,1,0,Q,0,mid),neg=acts(z,-1,0,Q,0,mid);
   auto pos2=acts(z,1,Q,1-Q,mid,z-mid),neg2=acts(z,-1,Q,1-Q,mid,z-mid);
   double mcont=cont(z-mid,sqrt(Q)).first;
   double q=cont(z,0).first;
   for(int i=0;i<=2*n;i++){
    double y=(i-n)/(double)rate;
    double l=y*y+t*y+C*z*z+q-t*t/12-al;
    double r=(y+z)*(y+z)/2+2*t*y+tail+C-t*t*2/3-2*al;
    double m=(y+mid)*(y+mid)/(1+Q)+t*((1+Q)*(y-mid)+2*Q*z)-t*t*pow(1+Q,3)/12-al*(1+Q)+C*((z-mid)*(z-mid)+Q)+mcont;
    double base=max({m,l,r})-C*y*y;
    auto a=choose(pos,y,1,base),b=choose(neg,y,-1,base);
    auto u=choose(pos2,y,1,base),v=choose(neg2,y,-1,base);
    out[i]+=pg*pz*comb(combine(a,b),combine(u,v));
    }
   }
 }
 double gain=out[n];
 al+=gain/1.25;
 double dmin=1e5;
 for(int i=0;i<=2*n;i++)w[i]=out[i]-gain;
 for(int i=1;i<2*n;i++)dmin=min(dmin,(w[i-1]-2*w[i]+w[i+1])*rate*rate);
 cout<<al<<" "<<gain<<" "<<dmin<<endl;
}
int main(int argc,char**argv){
 int m,k;cin>>m>>k;normal.resize(m);cells.resize(k);drifts.resize(k);
 for(auto &[g,p]:normal)cin>>g>>p;
 for(int j=0;j<k;j++){
 int a;cin>>drifts[j]>>a; cells[j].resize(a);
 for(auto &v:cells[j])cin>>v.low>>v.pr>>v.m>>v.p>>v.vm>>v.vu>>v.mu>>v.sig;
 }
 Q=atof(argv[5]); double d=atof(argv[1]);t=pow(d,1.5);C=atof(argv[2]);al=atof(argv[3]);rate=atoi(argv[4]);n=5*rate;
 w.resize(2*n+1);
 for(int i=0;i<=2*n;i++){double y=(i-n)/(double)rate;w[i]=(1-C)*y*y+t*y;}
 for(int i=0;i<8;i++)step();
 cerr<<"optimal "<<al/d<<endl;
 cout<<"["; for(auto v:w)cout<<llround(v*1e6)<<",";cout<<"]"<<endl;
}
