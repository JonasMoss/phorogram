// By an AI agent. Prints the first estimate of pilot.hpp for a small example, no shortcut, one shift. For check.py.
#include "pilot.hpp"
int main(int a,char**v){int J=atoi(v[1]);vector<int>c(1<<J);long n=0;for(int&x:c){cin>>x;n+=x;}Opt o;o.exact=1;o.S=atoi(v[2]);for(D z:treePilot(c,J,n,o))printf("%.6f\n",z);}
