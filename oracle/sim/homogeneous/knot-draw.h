// Independent uniform bit stream model. No library transcendental functions.
#include <cstdint>
#include <cfloat>
static_assert(FLT_EVAL_METHOD==0 && DBL_MANT_DIG==53);
struct Bits{
 FILE *f=fopen("/dev/urandom","rb");
 ~Bits(){fclose(f);}
 uint64_t word(){uint64_t b;if(!f||fread(&b,8,1,f)!=1)abort();return b;}
 // Uniform represented by nearer endpoint and distance.
 double small(bool& upper){
   uint64_t b=word();
   upper=b>>63;
   uint64_t v=upper?~b:b;
   if(v<(1ULL<<28))abort();
   if(v<(1ULL<<54))return (double(v)+double(word())*0x1p-64)*0x1p-64;
   return double(v)*0x1p-64;
 }
};
inline double twiceAtanh(double x){
 double s=x,p=x;
 for(int i=3;i<=35;i+=2){p*=x*x;s+=p/i;}
 return 2*s;
}
inline double neglog(double x){
 int e=0;
 while(x<.5){x*=2;e++;}
 return e*.69314718055994530942+twiceAtanh((1-x)/(1+x));
}
inline double ray(Bits& gen){
 bool upper;double x=gen.small(upper);
 return sqrt((upper?twiceAtanh(x/(2-x)):neglog(x))/32);
}
inline double sine(double a){
 double s=a,p=a;
 for(int i=2;i<=22;i+=2){p*=(-a*a)/(i*(i+1));s+=p;}
 return s;
}
inline double tail(double x){
 if(!(x>0&&x<160))abort();
 double a=x/1024,p=a,s=a;
 for(int i=2;i<=13;i++){p*=(-a)/i;s+=p;}
 for(int i=0;i<10;i++)s=s*(2-s);
 return neglog(min(1.,s));
}
