from pathlib import Path
s=Path('z_bell.cpp').read_text()
s=s.replace('double t,al,C;', 'double t,al,C,Q;')
s=s.replace('vector<row> acts(double z,int s){','vector<row> acts(double z,int s,double r,double g,double x0,double dx){')
s=s.replace('double b=drifts[j],v=z-s*b;', 'double b=drifts[j],v=dx-s*sqrt(g)*b;')
s=s.replace('double x=s*m+v*p,vx=vm+v*v*vu+2*s*v*mu,xu=s*mu+v*vu;', '''double x=x0+s*sqrt(g)*m+v*p,vx=g*vm+v*v*vu+2*s*v*sqrt(g)*mu,xu=(s*sqrt(g)*mu+v*vu)*g;
   sig=sqrt(r+g*sig*sig);
   vu*=g*g;
   p=r+g*p;''')
s=s.replace('t*t*(h*h*h+(4+2*p)*vu)', 't*t*(h*h*h+(3+2*p+r+g)*vu)')
s=s.replace('double first=(s*(2*C*z+t+beta-x*inv)-low*(.5+C))/(1+inv);','''auto fcrit = [&](double q,double loc){
      return (s*(2*C*z+t*(1+q)+beta-x*inv*(1-q)-(1+2*C)*loc)-sqrt(g)*low*(.5+C))/(1+inv*(1-q));
   };
   double first=fcrit(r,x0);''')
s=s.replace('double second=s*(2*t+beta-z)+(1+2*C)*b-low*(.5+C);','double second=fcrit(r+g,x0+v);')
s=s.replace('void step(){','''dist combine(const dist& a,const dist& b){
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
void step(){''')
s=s.replace('auto pos=acts(z,1),neg=acts(z,-1);','''for(auto [g,pg]:normal){
   if(abs(g)>3.25 || abs(z)>3.5)continue;
   double mid=Q*z+sqrt(Q*(1-Q))*g;
   auto pos=acts(z,1,0,Q,0,mid),neg=acts(z,-1,0,Q,0,mid);
   auto pos2=acts(z,1,Q,1-Q,mid,z-mid),neg2=acts(z,-1,Q,1-Q,mid,z-mid);
   double mcont=cont(z-mid,sqrt(Q)).first;''')
s=s.replace('double base=max(l,r)-C*y*y;', '''double m=(y+mid)*(y+mid)/(1+Q)+t*((1+Q)*(y-mid)+2*Q*z)-t*t*pow(1+Q,3)/12-al*(1+Q)+C*((z-mid)*(z-mid)+Q)+mcont;
    double base=max({m,l,r})-C*y*y;''')
s=s.replace('out[i]+=pz*comb(a,b);', '''auto u=choose(pos2,y,1,base),v=choose(neg2,y,-1,base);
    out[i]+=pg*pz*comb(combine(a,b),combine(u,v));
    }''')
s=s.replace('double d=atof(argv[1]);','Q=atof(argv[5]); double d=atof(argv[1]);')
s=s.replace('for(int i=0;i<12;i++)step();','for(int i=0;i<8;i++)step();')
Path('midscore.cpp').write_text(s)
