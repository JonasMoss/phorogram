// Fluctuation of the cost of one block given the clock (statement (C) of notes/wip/no-jump.md).
// Block of l-length s, start at height 0, free end, price 0, clock with jumps < s^2 and total time in [s^2/4,s^2].
// Two independent draws of all heights with the same clock: prints quantiles of |H-H'|/s (all values go to stderr).
// usage: block s reps seed cap [A]     points in |z|<=A s^1.5, default 1.5
#define main unused
#include "state.cpp"
#undef main
#include <algorithm>
int main(int c,char**v){ double s=atof(v[1]); int reps=atoi(v[2]); long seed=atol(v[3]); cap=atof(v[4]); double W=(c>5?atof(v[5]):1.5)*pow(s,1.5); vector<double> Q; int bad=0;
  for(int rep=0;rep<reps;rep++){ mt19937_64 g(seed+rep); exponential_distribution<double> E(2*W); normal_distribution<double> N; uniform_real_distribution<double> U(-W,W);
    while(1){ d={0}; double x=0,T=0; bool ok=true; while(ok){ double h=E(g); bool last=x+h>s; if(last)h=s-x; double m=N(g),t=h*h/m/m; T+=t; ok=t<s*s&&T<s*s; if(last){tail=t;break;} x+=h; d.push_back(t); } if(ok&&T>s*s/4)break; }
    n=d.size(); double H[2]; for(int k=0;k<2;k++){ z.assign(n,0); for(int i=1;i<n;i++)z[i]=U(g); V F; H[k]=forward(F); }
    if(max(H[0],H[1])>1e17){bad++;continue;} Q.push_back(fabs(H[0]-H[1])/s); fprintf(stderr,"%g\n",Q.back()); }
  sort(Q.begin(),Q.end()); printf("s=%g samples %d no chain %d  |H-H'|/s: median %.3f  90%% %.3f  95%% %.3f  99%% %.3f\n",s,(int)Q.size(),bad,Q[Q.size()/2],Q[Q.size()*.9],Q[Q.size()*.95],Q[Q.size()*.99]); }
