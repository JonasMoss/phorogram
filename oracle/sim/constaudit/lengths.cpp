// Borel renewal count by scaled edge length in complete cycles at z=2^-20.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
using R=long double;
constexpr int den=1<<20,H=256;
int main(){
    vector<R> cdf;
    R p=expl(-1.L),sum=0;
    for(int i=1;i<=den;i++){
        sum+=p; cdf.push_back(sum);
        p*=expl((i-1)*log1pl(1.L/i)-1);
    }
    puts("r,M,a,b,c,d,e");
    for(int rep=0;rep<32;rep++){
        mt19937_64 rng(4251234+rep);
        auto uniform=[&](){return generate_canonical<R,64>(rng);};
        int hist[5]={},M=0;
        for(int c=0;c<32;c++){
            vector<long> t{0};
            vector<R> v{0};
            vector<int> m{0},prev{0};
            R phase=uniform();
            while(true){
                ++M;
                auto it=lower_bound(cdf.begin(),cdf.end(),uniform());
                if(it==cdf.end()){hist[4]++;break;}
                long k=1+(it-cdf.begin()), b=t.back()+k;
                R best=1e100L,bias=0;
                int least=0,par=0;
                for(int i=int(t.size())-1;i>=0;i--){
                    long a=t[i],h=b-a;
                    if(i+1<int(t.size())){
                        if((t[i+1]-a)*(b-t[i+1])>den||k*(h-k)>den)break;
                        bias+=R(t[i+1]-a)*(b-t[i+1])*h/(4.L*den*den);
                    }
                    R y=h*(phase-(a+b)/(2.L*den));
                    R e=y-roundl(y),val=v[i]+bias+e*e/h;
                    if(val<best-1e-14L || (abs(val-best)<=1e-14L && m[i]+1<least)){
                        best=val;least=m[i]+1;par=i;
                    }
                }
                t.push_back(b);v.push_back(best);m.push_back(least);prev.push_back(par);
            }
            for(int j=t.size()-1;j>0;j=prev[j]){
                long h=t[j]-t[prev[j]];
                hist[(h>H/2)+(h>H)+(h>2*H)+(h>4*H)]++;
            }
        }
        printf("%d,%d",rep,M);
        for(int x:hist)printf(",%d",x);
        puts("");
    }
}
