// Certified optimal histograms for three convex problems. See ../../local-model.md.
//   Local:  sum h^3/12 + (k-N h)^2/(N h)       Poisson points of rate N on [0,T]
//   Linear: n * integral (H-f)^2               f(x)=1/2+x on [0,1], n observations
//   Parabola: the same with f(x)=6x(1-x), a density with zeros and a flat point
// A knot is a pair (rank r, time t) with t in the closed gap [X_r,X_{r+1}].
// Cells = intervals of knots. Every bin cost is, up to telescoping terms, jointly convex in its
// two knots, so a tangent at the cell centers bounds it from below. Prices p remove
// the first-order loss. Cells whose lower bound exceeds the best partition found are discarded,
// the rest are divided. A bin that meets the empirical staircase strictly inside a gap
// is never optimal, which limits the bins to be tried ("first contact").
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;

struct Local {
  double N,T;
  double end() const {return T;}
  double width(double) const {return 1/(N*sqrt(sqrt(N)));}           // first resolution
  double gap(double) const {return 1/N;}
  double cost(double s,double t,int k) const {double h=t-s,r=k-N*h; return h*h*h/12+r*r/(N*h);}
  // gradients of the convex form k^2/(N h)+h^3/12
  void grad(double s,double t,int k,double&cs,double&ct) const {double h=t-s,H=k/h; ct=h*h/4-H*H/N; cs=-ct;}
  // length at which the derivative of the convex form equals a, after shifting the linear part
  double at(double a,int k) const {double q=double(k)*k/N,d=sqrt(a*a+q); return sqrt(2*(a>0?a+d:q/(d-a)));}
  double ls(double,double,int) const {return 0;}                     // slopes of the remaining terms
  double lt(double,double,int) const {return 0;}
  double rest(double,double,int) const {return 0;}                   // their second-order part
  double noise(double) const {return sqrt(N);}
  double S1(double) const {return N;}                                // telescoping term S(t)=N t
  double S2() const {return 0;}
  double dS(double a,double b) const {return N*(b-a);}
  double bias(double h) const {return h*h*h/12;}
  double curv(double h,int k) const {return h/2+2.*k*k/(N*h*h*h);}
  double unit() const {return .25;}
  // slopes k/h compatible with a noise cost at most C, for lengths >= h and right knots <= end
  void range(double,double,double h,double C,double,double&lo,double&hi) const {double d=sqrt(N*C/h); lo=N-d; hi=N+d;}
  bool empty(double) const {return N<(getenv("EMPTY")?atof(getenv("EMPTY")):10);}
};
struct Linear {
  double n;
  double f(double x) const {return .5+x;}
  double end() const {return 1;}
  double width(double x) const {double v=pow(n,2/3.)*pow(f(x),4/3.); return 1/(n*f(x)*sqrt(sqrt(v)));}
  double gap(double x) const {return 1/(n*f(x));}
  double cost(double s,double t,int k) const {double h=t-s,r=k/n-h*f(.5*(s+t)); return n*(h*h*h/12+r*r/h);}
  void grad(double s,double t,int k,double&cs,double&ct) const {double h=t-s,H=k/(n*h),q=n*H*H; ct=-q-k; cs=q-k;}
  double at(double a,int k) const {return a<0?k/sqrt(-a*n):1e300;}
  double ls(double,double,int k) const {return -k;}
  double lt(double,double,int k) const {return -k;}
  double rest(double,double,int) const {return 0;}
  double noise(double x) const {return pow(n,1/3.)*pow(f(x),2/3.);}
  double S1(double x) const {return n*f(x)*f(x);}
  double S2() const {return n*1.5;}                                  // sup |S''|/2
  double dS(double a,double b) const {double h=b-a,m=f(.5*(a+b)); return n*h*(m*m+h*h/12);}
  double bias(double h) const {return n*h*h*h/12;}
  double curv(double h,int k) const {return 2.*k*k/(n*h*h*h);}
  double unit() const {return .25/cbrt(n);}
  void range(double s0,double,double h,double C,double end,double&lo,double&hi) const {
    double d=sqrt(C/(n*h)); lo=n*(f(s0+h/2)-d); hi=n*(f(min(1.,end))+d);}
  bool empty(double x) const {return n*n*pow(f(x),4)<1000;}         // local rate below 10
};

struct Parabola {
  double n;
  double f(double x) const {return 6*x*(1-x);}
  double mean(double s,double t) const {return 3*(s+t)-2*(s*s+s*t+t*t);}
  double end() const {return 1;}
  double rate(double x) const {double g=max(abs(6-12*x),12*pow(n,-.2)),v=max(f(x),1/sqrt(n)); return pow(n,2/3.)*pow(v,4/3.)/pow(g,2/3.);}
  double width(double x) const {return 1/(n*max(f(x),1/sqrt(n))*sqrt(sqrt(max(1.,rate(x)))));}
  double cost(double s,double t,int k) const {double h=t-s,r=k/n-h*mean(s,t),a=6*(1-s-t); return n*(h*h*h*(a*a/12+.2*h*h)+r*r/h);}
  void grad(double s,double t,int k,double&cs,double&ct) const {double h=t-s,H=k/(n*h),q=n*H*H; ct=-q+lt(s,t,k); cs=q+ls(s,t,k);}
  double at(double a,int k) const {return a<0?k/sqrt(-a*n):1e300;}
  double ls(double s,double t,int k) const {return k*(4*(2*s+t)-6);}
  double lt(double s,double t,int k) const {return k*(4*(s+2*t)-6);}
  double rest(double a,double b,int k) const {return 4*k*(a*a+a*b+b*b);}
  double noise(double x) const {return sqrt(rate(x));}
  double S1(double x) const {return n*f(x)*f(x);}
  double S2() const {return n*3.5;}
  double dS(double a,double b) const {double h=b-a,m=.5*(a+b),v=f(m),g=6-12*m; return n*h*(v*v+h*h/12*(g*g-12*v)+.45*h*h*h*h);}
  double bias(double h) const {return n*.2*pow(h,5);}
  double curv(double h,int k) const {return 2.*k*k/(n*h*h*h)+8*k;}
  double unit() const {return .25/cbrt(n);}
  void range(double s0,double,double h,double C,double end,double&lo,double&hi) const {
    double d=sqrt(C/(n*h)); end=min(1.,end); lo=n*(min(f(s0),f(end))-d); hi=n*((s0<.5&&end>.5?1.5:max(f(s0),f(end)))+d);}
  bool empty(double x) const {return !getenv("FULL")&&rate(x)<10;} // FULL=1: occupied bins only
};

// P = inherited bound on B, L = best value through centers, e = 1 if the bin on the left is empty, 2 at the end
struct Cell {double t,w,p,F,B,P,L; int r,q,e;};
struct Edge {int j; float c; double lb;};
struct Result { double ub=0,gap=0; int cmin=0,cmax=0,stages=0,pieces=0; size_t cells=0,edges=0; bool ok=true;
  vector<double> t; vector<int> r; vector<char> pin; };

template<class M> struct Solver {
  M m; const vector<double>&x; int n; vector<double> X; Result R;
  double tol,smooth=2,lam=1.5,fac=3,wid=1.5; int div,maxstage=60; bool verbose=false,strict=getenv("STRICT"),contact=!getenv("NOCONTACT"),stat=!getenv("NOSTAT"); size_t limit=6000000;
  vector<pair<double,double>> guide;
  vector<Cell> C; vector<int> st,off; vector<Edge> E; vector<double> pi,po,stiff; int r0,r1; double U; // current piece
  Solver(M mm,const vector<double>&xx,double tl=1e-10,int d=8):m(mm),x(xx),n(xx.size()),tol(tl),div(d){
    if(getenv("SM"))smooth=atof(getenv("SM")); if(getenv("LAM"))lam=atof(getenv("LAM")); if(getenv("WID"))wid=atof(getenv("WID")); if(getenv("FAC"))fac=atof(getenv("FAC"));
    X.resize(n+2);X[0]=0;X[n+1]=m.end();for(int i=0;i<n;i++)X[i+1]=x[i];}
  double slack(const Cell&a) const {return abs(a.p+m.S1(a.t))*a.w+m.S2()*a.w*a.w;}
  // minimum over both cells of the bin cost corrected by the prices
  double bound(const Cell&a,const Cell&b,int k,double c) const {
    if(a.w==0&&b.w==0)return c;
    double h0=b.t-a.t,pa=a.p+m.ls(a.t,b.t,k),pb=b.p-m.lt(a.t,b.t,k),u=-a.w-b.w,v=a.w+b.w,d,s,t; // d = change of length
    if(h0+u<0)u=-h0;
    if(pa>pb){ double q=a.w-b.w,d1=m.at(pa,k)-h0,d2=m.at(pb,k)-h0; d=d1<q?d1:max(q,d2); d=min(v,max(u,d));
      s=max(-a.w,-b.w-d); }
    else { double q=b.w-a.w,d1=m.at(pb,k)-h0,d2=m.at(pa,k)-h0; d=d1<q?d1:max(q,d2); d=min(v,max(u,d));
      s=min(a.w,b.w-d); }
    t=d+s; bool pos=b.t+t>a.t+s; if(!pos&&k)return 0;
    return (pos?m.cost(a.t+s,b.t+t,k):0)+m.dS(a.t,a.t+s)+a.p*s-m.dS(b.t,b.t+t)-b.p*t-m.rest(s,t,k);
  }
  double coarse(){ // a partition from a thin set of knots
    vector<pair<double,int>> s{{0,0}}; double u=m.unit()/12,last=0;
    for(int i=1;i<=n;i++) if(X[i]-last>u){s.push_back({X[i],i-1});s.push_back({X[i],i});last=X[i];}
    s.push_back({m.end(),n}); int K=s.size(); vector<double> V(K,1e300); vector<int> q(K,0); V[0]=0;
    for(int i=1;i<K;i++)for(int j=i-1;j>=0;j--){double h=s[i].first-s[j].first; if(h<=0)continue; if(m.bias(h)>V[i])break;
      if(s[i].second<=s[j].second&&!(j==0&&s[i].second==0))continue;
      double v=V[j]+m.cost(s[j].first,s[i].first,s[i].second-s[j].second); if(v<V[i]){V[i]=v;q[i]=j;}}
    // smoothed marginal values along the path, as first prices
    vector<int> path; for(int i=K-1;i>0;i=q[i])path.push_back(i); path.push_back(0); reverse(path.begin(),path.end());
    int L=path.size()-1; vector<double> e(L),h(L);
    for(int i=0;i<L;i++){auto&a=s[path[i]],&b=s[path[i+1]];double cs,ct;m.grad(a.first,b.first,b.second-a.second,cs,ct);h[i]=b.first-a.first;e[i]=.5*(ct-cs)+m.S1(.5*(a.first+b.first));}
    guide.clear(); for(int i=0;i<=L;i++){ double A=0,W=0,t=s[path[i]].first,l=m.unit()*lam;
      for(int j=0;j<L;j++){double d=abs(.5*(s[path[j]].first+s[path[j+1]].first)-t)-h[j]/2;if(d<4*l){double w=h[j]*exp(-max(0.,d)/l);A+=w*e[j];W+=w;}}
      guide.push_back({t,A/W}); }
    return V[K-1];
  }
  double price(double t) const { auto it=lower_bound(guide.begin(),guide.end(),make_pair(t,-1e300)); if(it==guide.begin())return it->second; if(it==guide.end())return guide.back().second;
    auto a=it-1; double z=(t-a->first)/(it->first-a->first+1e-300); return a->second+z*(it->second-a->second); }
  vector<Cell> first(){
    vector<Cell> C;
    for(int r=0;r<=n;r++)for(int e=0;e<=int(m.empty(X[r])||m.empty(X[r+1]));e++){
      double a=X[r],b=X[r+1]; auto add=[&](double t,double w){C.push_back({t,w,price(t)-m.S1(t),0,0,0,0,r,-1,e});};
      if(e==0&&(r==0||b>a))add(a,0);
      if(b>a){int k=max(1,int(ceil((b-a)/(1.5*wid*m.width(a))))); for(int i=0;i<k;i++)add(a+(b-a)*(i+.5)/k,(b-a)/k/2); if(r<n)add(b,0);}
    }
    C.push_back({m.end(),0,-m.S1(m.end()),0,0,0,0,n,-1,2});
    for(auto&c:C)c.P=-slack(c); // the remaining cost is >= 0, its price-corrected value >= -slack
    return C;
  }
  bool live(int i,const Edge&e) const {return C[i].F+e.lb+C[e.j].B<=U+tol;}
  // value of a bin between cell i, with slope p and curvature v of its value, and the center of cell j
  double step(int i,int j,bool right,double p,double v,double&pj,double&vj) const {
    const Cell&a=C[i],&b=C[j]; int k=abs(b.r-a.r); double d=0,cs,ct,h0=abs(b.t-a.t),c2=m.curv(h0,k);
    auto grad=[&]{ if(right)m.grad(a.t+d,b.t,k,cs,ct); else m.grad(b.t,a.t+d,k,cs,ct); };
    grad();
    if(a.w>0)for(int it=0;it<2;it++){ // Newton steps for min over d of p d + v d^2/2 + cost
      double g=(right?p+cs:ct-p)+v*d; double o=d; d=min(a.w,max(-a.w,d-g/(v+c2+1e-300)));
      double lo=.3*h0; if(right)d=min(d,h0-lo);else d=max(d,lo-h0); if(d==o)break; c2=m.curv(right?h0-d:h0+d,k); grad(); }
    pj=right?ct:-cs; vj=(a.w==0||abs(d)>=a.w*.999)?c2:c2*v/(c2+v+1e-300);
    double l=smooth*m.noise(a.t)*max(a.w,b.w),g=h0*h0/(h0*h0+l*l); pj=g*pj+(1-g)*(p+m.S1(a.t)-m.S1(b.t)); // damp the noise of short bins
    double c=right?m.cost(a.t+d,b.t,k):m.cost(b.t,a.t+d,k), q=right?p:-p;
    return c+q*d+.5*v*d*d*(a.w>0)+m.dS(a.t,a.t+d)*(right?1:-1);
  }
  // forward pass over the cells, creating bins, then backward pass
  bool pass(){
    int K=C.size(); r0=C[0].r;r1=C[K-1].r;
    st.assign(r1-r0+2,0);for(auto&c:C)st[c.r-r0+1]++;for(int i=0;i<=r1-r0;i++)st[i+1]+=st[i];
    if(E.capacity()<=limit)E.reserve(limit+4096); // one allocation, never grown
    E.clear(); off.assign(K+1,0);
    double u=m.unit(),org=C[0].t; int nb=int((C[K-1].t-org)/u)+2; vector<double> bk(nb,1e300);
    for(auto&c:C){double v=max(0.,c.P-slack(c)); int a=int(max(0.,c.t-c.w-org)/u),b=min(nb-1,int((c.t+c.w-org)/u)); for(int i=a;i<=b;i++)bk[i]=min(bk[i],v);}
    for(auto&c:C){c.F=c.L=1e300;c.q=-1;} C[0].F=C[0].L=0;
    vector<pair<double,double>> S,S2; vector<double> cz;
    for(int i=0;i<K;i++){
      off[i]=E.size(); Cell&a=C[i]; if(a.F+a.P>U+tol)continue;
      double s0=a.t-a.w,s1=a.t+a.w,V=a.F-slack(a);
      auto edge=[&](int j,int k){ Cell&b=C[j]; if(!(b.t+b.w>a.t-a.w))return; bool ord=b.t>a.t; // an empty bin may lie inside one cell
        double c=ord?m.cost(a.t,b.t,k):1e30;
        double lb=bound(a,b,k,c); if(a.F+lb+b.P>U+tol)return;
        if(E.size()>limit)return;
        E.push_back({j,float(c),lb}); b.F=min(b.F,a.F+lb); if(ord&&a.L+c<b.L){b.L=a.L+c;b.q=i;} };
      if(!a.e)for(int j=i+1;j<st[a.r-r0+1];j++)if(C[j].e)edge(j,0);
      int b0=min(nb-1,int((s1-org)/u)),bc=-1; double C0=U+tol-V;
      // noise budget per time bucket, from the buckets beyond it
      cz.clear(); for(int b=b0;b<nb;b++){double h=max(0.,org+b*u-s1); double z=m.bias(h); if(z>C0)break; cz.push_back(C0-z-bk[b]);}
      for(int b=int(cz.size())-2;b>=0;b--)cz[b]=max(cz[b],cz[b+1]);
      S.assign(1,{0,1e300});
      for(int r=a.r+1;r<=r1&&!S.empty();r++){
        int k=r-a.r; double hm=X[r]-s1; int bb=int((X[r]-org)/u)-b0;
        if(hm>0&&(bb!=bc||k<8||k%16==0)){ bc=bb; if(bb>=int(cz.size())||cz[bb]<0)break; double lo,hi; m.range(s0,s1,hm,cz[bb],org+(b0+cz.size())*u,lo,hi);
          S2.clear(); for(auto&q:S){double l=max(q.first,lo),h=min(q.second,hi); if(l<=h)S2.push_back({l,h});} S.swap(S2); if(S.empty())break; }
        for(int j=st[r-r0];j<st[r-r0+1];j++){ const Cell&b=C[j]; double t0=b.t-b.w,t1=b.t+b.w; if(t1<=s0||b.e==1)continue;
          double lo=k/(t1-s0),hi=t0>s1?k/(t0-s1):1e300; bool ok=false;
          for(auto&q:S)if(q.first<=hi*(1+1e-13)&&q.second>=lo*(1-1e-13)){ok=true;break;}
          if(ok)edge(j,k); }
        if(!(X[r+1]>s1))continue;
        double kl=k/(X[r+1]-s1)*(1+1e-13),kh=k/(X[r]-s0)*(1-1e-13); // slopes that meet the staircase in this gap
        if(contact&&kl<kh){ S2.clear(); for(auto&q:S){ if(q.second<=kl||q.first>=kh){S2.push_back(q);continue;}
            if(q.first<=kl)S2.push_back({q.first,kl});
            if(q.second>=kh)S2.push_back({kh,q.second}); }
          S.swap(S2); }
      }
    }
    if(E.size()>limit)return false;
    off[K]=E.size();
    if(C[K-1].L<U)U=C[K-1].L;
    for(auto&c:C)c.B=1e300;
    C[K-1].B=0;
    for(int i=K-1;i>=0;i--)for(int e=off[i];e<off[i+1];e++)C[i].B=min(C[i].B,E[e].lb+C[E[e].j].B);
    // Prices and curvatures: value functions are modelled as quadratics on each cell. A step
    // moves the known knot inside its cell to its best place for the new knot at a center.
    pi.assign(K,0);po.assign(K,0);stiff.assign(K,0); vector<double> Q(K,1e300),v(K,1e300);
    for(int i=0;i<K;i++)pi[i]=po[i]=C[i].p;
    Q[0]=0;
    for(int i=0;i<K;i++)if(Q[i]<1e299)for(int e=off[i];e<off[i+1];e++){ int j=E[e].j; if(E[e].c>1e29f)continue; double p,c2,z=Q[i]+step(i,j,true,pi[i],v[i],p,c2); if(z<Q[j]){Q[j]=z;pi[j]=p;v[j]=c2;} }
    for(int i=1;i<K;i++)if(Q[i]<1e299)stiff[i]=v[i];
    Q.assign(K,1e300);v.assign(K,1e300);Q[K-1]=0;
    for(int i=K-1;i>=0;i--)for(int e=off[i];e<off[i+1];e++){ int j=E[e].j; if(Q[j]>1e299||E[e].c>1e29f)continue; double p,c2,z=Q[j]+step(j,i,false,po[j],v[j],p,c2); if(z<Q[i]){Q[i]=z;po[i]=p;v[i]=c2;} }
    for(int i=0;i<K-1;i++)if(Q[i]<1e299)stiff[i]+=v[i];
    return true;
  }
  // A knot strictly between observations is stationary: the marginal costs of its two bins agree.
  // Removes bins and cells for which no pair of surviving neighbours allows this.
  void stationary(){
    int K=C.size(); vector<double> a0(K,1e300),a1(K,-1e300),b0(K,1e300),b1(K,-1e300);
    auto slope=[&](int i,const Edge&q,double&lo,double&hi,bool left){ const Cell&a=C[i],&b=C[q.j]; int k=b.r-a.r; double h=b.t-a.t,u=a.w+b.w,cs,ct,z=1e-12;
if(h-u<=0)lo=k?-1e300:-1; else {m.grad(0,h-u,k,cs,ct);lo=ct-m.lt(0,h-u,k);} m.grad(0,h+u,k,cs,ct);hi=ct-m.lt(0,h+u,k);
      double c0=left?m.lt(a.t,b.t,k):-m.ls(a.t,b.t,k),v=m.rest(1,1,k)*max(a.w,b.w); lo+=c0-v;hi+=c0+v; lo-=z*abs(lo);hi+=z*abs(hi);};
    for(int it=0;it<3;it++){
      fill(a0.begin(),a0.end(),1e300);fill(b0.begin(),b0.end(),1e300);fill(a1.begin(),a1.end(),-1e300);fill(b1.begin(),b1.end(),-1e300);
      for(int i=0;i<K;i++)for(int e=off[i];e<off[i+1];e++)if(live(i,E[e])){ int j=E[e].j; double lo,hi;
        slope(i,E[e],lo,hi,true);a0[j]=min(a0[j],lo);a1[j]=max(a1[j],hi); slope(i,E[e],lo,hi,false);b0[i]=min(b0[i],lo);b1[i]=max(b1[i],hi);}
      for(int i=0;i<K;i++)for(int e=off[i];e<off[i+1];e++)if(live(i,E[e])){ int j=E[e].j; double lo,hi; bool ok=true;
        if(C[j].w>0){slope(i,E[e],lo,hi,true);ok=lo<=b1[j]&&hi>=b0[j];} else if(j<K-1)ok=b1[j]>-1e299;
        if(ok&&C[i].w>0){slope(i,E[e],lo,hi,false);ok=lo<=a1[i]&&hi>=a0[i];} else if(ok&&i>0)ok=a1[i]>-1e299;
        if(!ok)E[e].lb=1e300; }
    }
    vector<char> in(K,0),out(K,0); for(int i=0;i<K;i++)for(int e=off[i];e<off[i+1];e++)if(live(i,E[e])){out[i]=1;in[E[e].j]=1;}
    for(int i=1;i<K-1;i++)if(!(in[i]&&out[i]))C[i].F=1e300;
  }
  void divide(const Cell&c,double p,double goal,vector<Cell>&D) const {
    if(c.w==0){D.push_back(c);D.back().P=c.B;return;}
    int div=max(1,int(ceil(min(double(this->div),c.w/goal)))); double w=c.w/div;
    for(int j=0;j<div;j++){ double t=c.t+(2*j+1-div)*w; Cell d=c; d.t=t;d.w=w;d.p=p;
      d.P=c.B-m.dS(c.t,t)-c.p*(t-c.t)-abs(p-c.p)*w; D.push_back(d);}
  }
  // smallest and largest occupied counts over the surviving partitions between cells a and b
  pair<int,int> range(int a,int b,double top) const {
    vector<int> lo(b-a+1,1<<30),hi(b-a+1,-1); lo[0]=hi[0]=0;
    for(int i=a;i<b;i++)if(hi[i-a]>=0)for(int e=off[i];e<off[i+1];e++){int j=E[e].j; if(j>b||!live(i,E[e])||C[i].F+E[e].lb+C[j].B>top+tol)continue;
      int o=C[j].r>C[i].r; lo[j-a]=min(lo[j-a],lo[i-a]+o);hi[j-a]=max(hi[j-a],hi[i-a]+o);}
    return {lo[b-a],hi[b-a]};
  }
  // Solves one piece. A knot at an observation that every surviving partition uses splits it.
  void piece(vector<Cell>&in,double ub,int stage){
    C.swap(in); U=ub; bool good=pass(); int K=C.size(); R.stages=max(R.stages,stage); R.cells=max(R.cells,C.size()); R.edges=max(R.edges,E.size());
    if(!good){R.ok=false;return;}
    double gap=U-C[K-1].F; if(stat)stationary(); vector<int> cross(K+1,0);
    for(int i=0;i<K;i++)for(int e=off[i];e<off[i+1];e++)if(live(i,E[e])){cross[i+1]++;cross[E[e].j]--;}
    vector<int> cut; for(int i=0,s=0;i<K;i++){s+=cross[i]; if(i==0||i==K-1||(C[i].w==0&&s==0&&C[i].F+C[i].B<=U+tol))cut.push_back(i);}
    if(verbose)fprintf(stderr,"stage %d K %d edges %zu U %.10g gap %.3g w %.2g count %d..%d pieces %zu\n",stage,K,E.size(),U,gap,C[K/2].w,range(0,K-1,U).first,range(0,K-1,U).second,cut.size()-1);
    struct Sub {vector<Cell> c; double U; bool done; int lo,hi; double gap; vector<Cell> path;}; vector<Sub> sub;
    vector<double> L(K); vector<int> q(K);
    for(size_t z=1;z<cut.size();z++){
      int a=cut[z-1],b=cut[z]; Sub s; 
      for(int i=a;i<=b;i++)L[i]=1e300;
      L[a]=0; for(int i=a;i<b;i++)if(L[i]<1e299)for(int e=off[i];e<off[i+1];e++){int j=E[e].j; if(j>b||E[e].lb>1e299||E[e].c>1e29f)continue;
        double v=L[i]+m.cost(C[i].t,C[j].t,C[j].r-C[i].r); if(v<L[j]){L[j]=v;q[j]=i;}}
      s.U=L[b]; double base=C[a].F+C[b].B,lb=C[b].F-C[a].F; s.gap=s.U-lb; auto c=range(a,b,base+s.U); s.lo=c.first;s.hi=c.second; if(s.hi<0||s.gap<-1e-9){R.ok=false;return;} // cannot happen if the bounds are valid
      if(strict&&s.lo==s.hi&&s.gap>=tol&&stage<maxstage){ // go on until one list of ranks is left
        int g=0,last=-1; for(int i=a;i<=b;i++)if((i==a||i==b||C[i].F+C[i].B<=base+s.U+tol)&&C[i].r!=last){g++;last=C[i].r;}
        if(g-1>s.lo)s.hi=s.lo+100000; }
      double goal=0; {int c=0;for(int i=b;i!=a;i=q[i]){c++;goal+=stiff[i]*C[i].w*C[i].w;} goal=min(goal,s.gap)/fac/c; } s.done=s.lo==s.hi||s.gap<tol||stage>=maxstage;
      if(s.done){for(int i=b;i!=a;i=q[i])s.path.push_back(C[i]);reverse(s.path.begin(),s.path.end());}
      else for(int i=a;i<=b;i++){ Cell c=C[i]; if(i>a&&i<b&&c.F+c.B>base+s.U+tol)continue;
        c.B-=C[b].B; divide(c,.5*(pi[i]+po[i]),sqrt(goal/(stiff[i]+1e-300)),s.c); }
      sub.push_back(move(s));
    }
    if(verbose)for(auto&s:sub)if(s.done&&s.lo!=s.hi)fprintf(stderr,"  open piece %d..%d gap %.3g U %.12g\n",s.lo,s.hi,s.gap,s.U);
    for(auto&s:sub){
      if(!s.done){piece(s.c,s.U,stage+1);continue;}
      R.pieces++; R.cmin+=s.lo;R.cmax+=s.hi>=s.lo+100000?s.lo:s.hi;R.ub+=s.U;R.gap+=s.gap;
      for(auto&c:s.path){R.t.push_back(c.t);R.r.push_back(c.r);R.pin.push_back(c.w==0);}
    }
  }
  // exact minimum for a fixed list of ranks: a convex problem, solved by coordinate Newton steps
  double polish(vector<double>&t,const vector<int>&r) const {
    int K=t.size(); for(int it=0;it<40000;it++){ double move=0;
      for(int i=1;i<K-1;i++){ double a,b,c,d,x=t[i]; int k1=r[i]-r[i-1],k2=r[i+1]-r[i];
        m.grad(t[i-1],x,k1,a,b);m.grad(x,t[i+1],k2,c,d);
        double y=x-(b+c)/(m.curv(x-t[i-1],k1)+m.curv(t[i+1]-x,k2)+1e-300);
        y=min(X[r[i]+1],max(X[r[i]],y)); y=max(y,t[i-1]+.2*(x-t[i-1]));y=min(y,t[i+1]-.2*(t[i+1]-x)); move=max(move,abs(y-x)*m.S1(x)); t[i]=y; }
      if(move<1e-10)break; }
    double z=0;for(int i=1;i<K;i++)z+=m.cost(t[i-1],t[i],r[i]-r[i-1]); return z;
  }
  Result solve(bool v=false){
    verbose=v; double u=coarse(); auto c=first(); R.t={0};R.r={0};R.pin={1}; piece(c,u,1); return R; }
};
