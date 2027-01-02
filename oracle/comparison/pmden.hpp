// The function pmden of the R package ftnonpar 0.1-88 (Davies and Kovac, GPL), with its default arguments, rewritten in C++. Included by rules.cpp
// bounds on the differences of Kuiper metrics of order 1 to 19, for these sample sizes
const int KX[7]={50,100,200,500,1000,2000,5000};
const D KB[19][7]={{0.307501980728653,0.220314152964105,0.157498224961261,0.101218629121418,0.0717806990191302,0.0508098522102511,0.0321599217349666},
{0.260975723191012,0.188679698351668,0.137057382929534,0.0881050582317245,0.0633510908581634,0.0449285678974546,0.0285894565096712},
{0.148978663288177,0.110940438285337,0.080922168300817,0.0525782956802672,0.0374876315772114,0.0269628371478656,0.0170712581613634},
{0.124382620372917,0.0952923972152614,0.069502435660574,0.0452402857283996,0.0328627738951723,0.0234861641266666,0.0150209787920118},
{0.0931979549885054,0.0721989123993246,0.0533914989167988,0.0353843290154652,0.0259823805766242,0.0185174716975161,0.0117425052969115},
{0.080181867346804,0.0628086817228552,0.0476545800307207,0.0316471006759641,0.0230176879538813,0.0164825579792217,0.010551360533595},
{0.0661650592780638,0.0526433140545621,0.0404992596271707,0.0270039151375531,0.019671300684033,0.0141403144918236,0.00911192652213594},
{0.0576892057496199,0.047291120062897,0.0363065131491498,0.0244300390839729,0.017840792812333,0.0128944894170847,0.0083147603774937},
{0.0497274415042684,0.0412695182684986,0.0319415193967662,0.0216317776162515,0.0159815894358178,0.0115404374512996,0.0074691950384487},
{0.0440930205642902,0.0371632683985669,0.0291764170236889,0.0199711130191836,0.0147851456503776,0.0108183394040534,0.00692649071583678},
{0.0386375955093702,0.0335325558345777,0.0264992890334411,0.0183791050868901,0.0136438144386473,0.00985636827251102,0.00638630984182286},
{0.0350372845631238,0.0306666019917607,0.0246776701228097,0.0171324304025882,0.0127252321205716,0.00922867868345428,0.00599548336578164},
{0.0316423784749728,0.0280847488931776,0.0227942157567389,0.0158230403649484,0.011929053040925,0.00864599572624527,0.00564937236258158},
{0.0290331314985375,0.0259967548049147,0.0212965842285101,0.0149711609910706,0.0112445050423623,0.0082202319675742,0.00535064138925489},
{0.025883090604231,0.0240572813028095,0.0200325810700139,0.014186955977593,0.0105454708236573,0.00776751548779649,0.00506143758819203},
{0.0232576453467689,0.0225364463917157,0.0188249152247203,0.0134862219744271,0.0100617604237537,0.00742707159158747,0.00481720923365059},
{0.0206750232753329,0.0208361558801763,0.017644365356675,0.0128059279425379,0.00958895744708681,0.00710294102891937,0.00459511562898805},
{0.0191363489411528,0.0194317742601465,0.0167332157118633,0.0121466576268726,0.00920060897330519,0.00677157289599328,0.00443133999240373},
{0.01789137940886,0.0183482298482047,0.0159440097924292,0.0116206451168149,0.00879431813865428,0.0064837615919975,0.004265070149443}};
struct Kuiper{const V&x;int n;V pmin,pmax;                                          // the k disjoint intervals with the largest sum of |x_b-x_a|, greedily
  struct M{int a,b;D v;};
  M easy(int l,int r)const{D mn=1e38,mx=-1e38;int i0=l,i1=l;for(int i=l;i<=r;i++){if(x[i]>mx)mx=x[i],i1=i;if(x[i]<mn)mn=x[i],i0=i;}return {min(i0,i1),max(i0,i1),mx-mn};}
  M hard(int l,int r)const{D s=x[l]<x[r]?1:-1;int hi=l,a=l,b=r;D best=-1e38;V lo(r-l+1);Vi li(r-l+1);lo[r-l]=s*x[r];li[r-l]=r;for(int i=r-1;i>=l;i--){if(s*x[i]<lo[i+1-l])lo[i-l]=s*x[i],li[i-l]=i;else lo[i-l]=lo[i+1-l],li[i-l]=li[i+1-l];}
    for(int i=l;i<=r;i++){if(s*x[i]>s*x[hi])hi=i;D d=s*x[hi]-lo[i-l];if(d>best)best=d,a=hi,b=li[i-l];}return {a,b,fabs(x[a]-x[l])+fabs(x[r]-x[b])-fabs(x[r]-x[l])};}
  V norms(int K)const{V o(K,0);M f=easy(0,n-1);vector<M>I={f};o[0]=fabs(x[f.b]-x[f.a]);vector<M>E,H;E={f.a>0?easy(0,f.a):M{0,0,-1e38},easy(f.b,n-1)};H={hard(f.a,f.b)};
    for(int k=1;k<K;k++){D best=-1e38;int w=-1;bool in=0;if(E[0].v>best&&I[0].a>0)best=E[0].v,w=0;for(int i=0;i<k;i++){if(H[i].v>best)best=H[i].v,w=i,in=1;if(E[i+1].v>best)best=E[i+1].v,w=i+1,in=0;}if(w<0)break;o[k]=o[k-1]+best;
      if(in){M c=H[w],u=I[w];I[w]={u.a,c.a,0};I.insert(I.begin()+w+1,{c.b,u.b,0});H[w]=hard(u.a,c.a);H.insert(H.begin()+w+1,hard(c.b,u.b));E.insert(E.begin()+w+1,easy(c.a,c.b));}
      else{M c=E[w];int l=w?I[w-1].b:0,r=w<k?I[w].a:n-1;I.insert(I.begin()+w,{c.a,c.b,0});H.insert(H.begin()+w,hard(c.a,c.b));E[w]=easy(l,c.a);E.insert(E.begin()+w+1,easy(c.b,r));}}return o;}};
int pmden(V x,V&edges,V&heights){int n=x.size();if(n<3)return -1;V sorted=x;D md;{V u=x;auto med=[](V v){sort(v.begin(),v.end());int m=v.size();return m%2?v[m/2]:(v[m/2-1]+v[m/2])/2;};D c=med(u);for(D&v:u)v=fabs(v-c);md=1.4826*med(u)/1000;}
  D gap=1e300;for(int i=1;i<n;i++)gap=min(gap,(x[i]-x[i-1])/(x[n-1]-x[0]));
  if(gap<1e-14){if(!(md>0))return -1;V w(n);for(int i=0;i<n;i++)w[i]=x[i]/md;for(int j=0;j<n;){int k=j;D f=floor(w[j]);while(k+1<n&&w[k+1]<f+1)k++;for(int i=j;i<=k;i++)w[i]=(D)(i-j+1)/(k-j+2)+f;j=k+1;}for(int i=0;i<n;i++)x[i]=w[i]*md;for(int i=1;i<n;i++)if(!(x[i]>x[i-1]))return -1;}        // the program spreads ties
  V B(19);for(int k=0;k<19;k++){if(n>5000)B[k]=KB[k][6]*sqrt(5000.)/sqrt((D)n);else if(n<=50)B[k]=KB[k][0];else{int i=0;while(KX[i+1]<n)i++;B[k]=KB[k][i]+(KB[k][i+1]-KB[k][i])*(n-KX[i])/(KX[i+1]-KX[i]);}}
  V F(n),eps(n,.5),lo(n),up(n),L(n),d(n);for(int i=0;i<n;i++)F[i]=(D)i/(n-1);eps[0]=eps[n-1]=0;Vi K,sg;V Y;
  for(int round=0;;round++){if(round>2000)return -1;for(int i=0;i<n;i++)lo[i]=F[i]-eps[i],up[i]=F[i]+eps[i];
    // the string, as in strings.c: starts at the upper, ends at the lower bound
    int act=2,mxi=1,mni=1,last=0;D mx=1e38,mn=-1e38;K={1};sg={0};Y={up[0]};while(act<=n){D t=x[act-1]-x[K.back()-1],nx=(act<n?up[act-1]-Y.back():lo[n-1]-Y.back())/t,nn=(act<n?lo[act-1]-Y.back():lo[n-1]-Y.back())/t;
      if(nn>mx){sg.push_back(1);K.push_back(mxi);Y.push_back(up[mxi-1]);act=mxi;last=1;mx=1e38;mn=-1e38;}else if(nx<mn){sg.push_back(-1);K.push_back(mni);Y.push_back(lo[mni-1]);act=mni;last=-1;mx=1e38;mn=-1e38;}
      else{if(nx<mx)mx=nx,mxi=act;if(nn>mn)mn=nn,mni=act;if(act==n){if(last){K.push_back(n);Y.push_back(lo[n-1]);sg.push_back(0);}else{last=-1;K={1};sg={-1};Y={up[0]};act=1;mni=mxi=1;}}}act++;}
    for(size_t k=0;k+1<K.size();k++){int a=K[k]-1,b=K[k+1]-1;D s=(Y[k+1]-Y[k])/(x[b]-x[a]);for(int i=a;i<b;i++)L[i]=Y[k]+s*(x[i]-x[a]);}L[n-1]=Y.back();
    for(int i=0;i<n;i++)d[i]=F[i]-L[i];V o=Kuiper{d,n}.norms(19);int hit=-1;for(int k=0;k<19&&hit<0;k++)if(o[k]-(k?o[k-1]:0)>B[k]+1e-8)hit=k;
    if(hit>=0){bool same=1;for(int i=1;i<n-1;i++){if(eps[i]>0){if(eps[i]!=B[hit]/2)same=0;eps[i]=B[hit]/2;}}if(same)return -1;continue;}                       // the program would go on forever
    int ir=floor(log((D)n))+3,ic=1;D p=exp(-1.),c=2*exp(-1.);while(log(c)<log(.95)/n){ic++;p/=ic;c+=p;}vector<char>k(n,0);bool any=0;
    {int i=1,j=1,run=0;auto mark=[&](int q){if(q>=1)k[q-1]=1,any=1;};for(;;){int m=0;for(;;){if(i>n)break;if(L[i-1]<=(D)j/n){if(run>=ir)mark(i),mark(i-1);run=0;m++;if(i<n){i++;continue;}}break;}if(m==0)run++;if(m>=ic)for(int q=i-m+1;q<=i;q++)mark(q);if(i==n)break;j++;if(j>200*n+1000)return -1;}}
    if(!any)break;for(int i=0;i<n;i++)if(k[i])eps[i]*=.9;}
  edges={sorted[0]};heights.clear();for(size_t k=0;k+1<K.size();k++){int a=K[k]-1,b=K[k+1]-1;D w=x[b]-x[a],h=sg[k]==sg[k+1]?(Y[k+1]-Y[k])/w:(F[b]-F[a])/w;edges.push_back(x[b]);heights.push_back(h);}return 0;}
