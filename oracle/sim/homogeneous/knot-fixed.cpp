// Count fixed before drawing paths. Same sample for the two fits.
#define KNOT_LIBRARY
#include "knot.cpp"
Stats fixed_fit(const vector<double>&w,int rate,double d,int m){
  int n=w.size()-1,S=n-m*rate;
  double h=d/rate;
  vector<vector<int>> pred(m+1,vector<int>(S+1));
  vector<double> last(S+1,-INFINITY),cur(S+1),l(S+1),b(S+1),inv(S+1);
  for(int i=0;i<=S;i++){l[i]=(rate+i)*h;inv[i]=1/l[i];b[i]=pow(l[i],3)/12;}
  last[0]=0;
  for(int k=1;k<=m;k++){
    for(int y=0;y<=S;y++){
      int j=k*rate+y;
      cur[y]=-INFINITY;
      for(int x=0;x<=y;x++){
        int i=(k-1)*rate+x;
        double dw=w[j]-w[i];
        double trial=last[x]+dw*dw*inv[y-x]-b[y-x]-l[y-x]*(w[j]+w[i]);
        if(trial>cur[y]){cur[y]=trial;pred[k][y]=x;}
      }
    }
    swap(last,cur);
  }
  Stats v;
  double next=INFINITY;
  for(int k=m,y=S;k>0;k--){
    int x=pred[k][y],j=k*rate+y,i=(k-1)*rate+x;
    double dw=w[j]-w[i],height=(i+j)*h/2+dw/l[y-x];
    v.count++;v.bias+=b[y-x];v.noise+=dw*dw/l[y-x];v.cross-=l[y-x]*(w[i]+w[j]);
    v.fall+=height>next;next=height;v.stuck+=x==y;y=x;
    if(k==1)assert(y==0);
  }
  assert(abs(last[S]-(v.noise-v.bias+v.cross))<1e-6);
  for(int j=1;j<=n;j++)v.cross+=h*(w[j-1]+w[j]);
  return v;
}
int main(){
  constexpr int rate=128,T=32,m=24,reps=512;
  double d=1.58,p=.24;
  vector<string> data(reps);
  #pragma omp parallel for
  for(int r=0;r<reps;r++){
    mt19937_64 engine(413813+r);normal_distribution<double> z;
    vector<double>w(T*rate+1);
    for(int i=1;i<=T*rate;i++)w[i]=w[i-1]+z(engine)*sqrt(d/rate);
    auto v=fixed_fit(w,rate,d,m),u=fit(w,rate,d,p);
    double diff=(u.noise-u.bias+u.cross-p*u.count)-(v.noise-v.bias+v.cross-p*m);
    assert(diff>=-1e-7 && (u.count!=m || abs(diff)<1e-7));
    ostringstream out;out<<setprecision(14);
    for(auto a:{v,u})
      out<<r<<','<<rate<<','<<d<<','<<p<<','<<T*d<<','<<a.count<<','<<a.bias<<','<<a.noise<<','<<a.cross<<','<<a.stuck<<','<<a.fall<<'\n';
    data[r]=out.str();
  }
  cout<<"rep,rate,delta,price,L,m,B,N,minus2X,floor_bins,down_jumps\n";
  for(auto&s:data)cout<<s;
}
