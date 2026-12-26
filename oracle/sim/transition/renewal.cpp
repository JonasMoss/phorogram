// Finite chain of Borel returns. Average over the linear tilt phase.
// Each jump K>=1/z+1 forces its endpoints. Optimise the runs between them.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
using R=long double;
using I=long long;

int solve(const vector<int>& gaps, R den, R phase, bool prune=true) {
    // z=1/den. The endpoint height is free on its lattice.

    vector<I> t{0};
    vector<R> v{0};
    vector<int> m{0};
    for(int k:gaps) {
        I b=t.back()+k;
        R best=1e100L,bias=0;
        int least=0;
        for(int i=int(t.size())-1;i>=0;i--) {
            I a=t[i],h=b-a;
            // Any interior contact with u*v>den rules out this edge.
            if(prune && i+1<int(t.size()) && (t[i+1]-a)*(b-t[i+1])>den) break;
            if(prune && i+1<int(t.size()) && k*(h-k)>den) break;
            // Subtract sum of individual cubics. Update by the junction cost.
            if(i+1<int(t.size()))
                bias+=R(t[i+1]-a)*(b-t[i+1])*h/(4.L*den*den);
            R y=h*(phase-(a+b)/(2.L*den));
            R e=y-roundl(y);
            R val=v[i]+bias+e*e/h;
            if(val<best-1e-14L || (abs(val-best)<=1e-14L && m[i]+1<least)) {
                best=val;least=m[i]+1;
            }
        }
        t.push_back(b);v.push_back(best);m.push_back(least);
    }
    return m.back();
}
int main(){
    for(int d=1;d<=128;d*=2) for(int r=0;r<100;r++) {
        mt19937 rng(3223+r); vector<int> test(60);
        for(auto& k:test) k=1+rng()%min(d,9);
        R u=(r+.1234L)/100;
        if(solve(test,d,u)!=solve(test,d,u,false)) return 1;
    }
    puts("den,rep,contacts,selected");
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<=25;j++) {
        const R extra[]={1/.499L,1/.501L,1/.75L,1/.99L,1/1.01L};
        R den=j<=20 ? R(1<<j) : extra[j-21];
        // Borel probabilities up to the forced-gap threshold.
        vector<R> cdf;
        R p=expl(-1.L),sum=0;
        for(int i=1;i<=den;i++){
            sum+=p; cdf.push_back(sum);
            p*=expl((i-1)*log1pl(1.L/i)-1);
        }
        for(int rep=0;rep<60;rep++) {
            mt19937_64 rng(1251234+rep+1000*j);
            auto uniform=[&](){return generate_canonical<R,64>(rng);};
            // Independent complete cycles. Randomising the incoming phase
            // separately preserves phase-averaged first moments.
            int cycles=max(40,int(20000*(1-sum))),total=0,contacts=0;
            vector<int> run;
            for(int c=0;c<cycles;c++) {
                run.clear();
                while(true) {
                    auto it=lower_bound(cdf.begin(),cdf.end(),uniform());
                    if(it==cdf.end()) break;
                    run.push_back(1+int(it-cdf.begin()));
                }
                contacts+=1+int(run.size());
                total+=1+solve(run,den,uniform());
            }
            printf("%.16Lg,%d,%d,%d\n",den,rep,contacts,total);
        }
    }
}
