#define main checker_main
#include "midscore-check.cpp"
#undef main
#include <random>
int main(){
 std::mt19937 gen(98765);
 for (int rep=0;rep<10000;rep++) {
  int count=0;
  auto row=[&](){ Z mass=S; Draw r;
   while(mass && r.size()<20){
    Z p=gen()%(mass+1);
    r.push_back({gen()%12+1LL,p,{++count,0,0}});
    mass-=p;
   }
   r.push_back({0,mass,{++count,0,0}});
   sort(r.begin(),r.end(),[](Choice a,Choice b){return a.key<b.key;});
   return r;
  };
  Draw a=row(), b=row();
  Draw d=combine(a,b,{0,S,{0,0,0}});
  assert(is_sorted(d.begin(),d.end(),[](Choice a,Choice b){return a.key<b.key;}));
  Big m[100]={};
  for(auto x:a)for(auto y:b)m[(x.key>=y.key?x:y).f.a]+=Big(x.p)*y.p;
  Z mass=0;
  for(auto x:d){if(x.f.a){assert(down(m[x.f.a])==x.p);m[x.f.a]=0;}mass+=x.p;}
  for(auto v:m)assert(v<S);
  assert(mass==S);
 }
 cout<<"10000 tie/thinning checks passed"<<endl;
}
