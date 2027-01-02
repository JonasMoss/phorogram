// By an AI agent. Prints the mean of pilot.hpp (before the subtraction and the cap) for a small example without shortcuts. For check.py. Arguments: J, shifts, pseudo-counts, 1 = weights or 0 = best tree
#include "pilot.hpp"
int main(int a,char**v){int J=atoi(v[1]);vector<int>c(1<<J);long n=0;for(int&x:c){cin>>x;n+=x;}Opt o;o.exact=1;o.S=atoi(v[2]);o.weights=atoi(v[4]);for(D z:mixture(c,J,n,atof(v[3]),o))printf("%.9f\n",z);}
