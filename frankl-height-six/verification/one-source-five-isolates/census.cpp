#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>
using Mask=uint32_t;
Mask bit(int i){return Mask(1)<<i;}
int pc(Mask x){return __builtin_popcount(x);}
template<class F> void each(Mask x,F f){
 while(x){int i=__builtin_ctz(x); x&=x-1; f(i);}
}
struct Evidence{int A=0,E=0,D=0; bool bounded=true;};
struct Census {
 int n,N,z;
 Mask full, forced=0;
 std::vector<int> optional;
 std::array<Mask,32> over{};
 long long families=0,eligible=0,pairs=0,repair=0,weighted=0,equality=0;
 std::vector<Mask> survivors;
 Census(int n_): n(n_),N(1<<n),z(N-1),full(n==5?~Mask(0):bit(N)-1) {
  for(int s=z;s>=0;--s){
   if(pc(s)>=n-1) forced|=bit(s); else optional.push_back(s);
   for(int t=s+1;t<N;++t) if((s&t)==s) over[s]|=bit(t);
  }
  std::stable_sort(optional.begin(),optional.end(),[](int x,int y){return pc(x)>pc(y);});
 }
 Mask safe(Mask P){
  Mask out=0;
  for(int t=0;t<N;++t){
   bool ok=true;
   each(P,[&](int r){if(!(P&bit(t|r)))ok=false;});
   if(ok)out|=bit(t);
  }
  return out;
 }
 Evidence score(int J, Mask S, const std::array<int,32>& h,const std::array<int,5>& margin){
  Evidence e;
  for(int i=0;i<n;++i)if(J&(1<<i))e.D+=margin[i];
  each(S,[&](int t){
   int m=4-2*pc(t&J);
   if(m<=0 || h[t]>=6)return;
   if(h[t]==5)e.A+=m;
   else if(h[t]==4)e.E+=m;
   else e.bounded=false;
  });
  return e;
 }
 void analyze(Mask P){
  ++families;
  int p=pc(P);
  std::array<int,5> f{},margin{};
  each(P,[&](int s){for(int i=0;i<n;++i)if(s&(1<<i))++f[i];});
  for(int i=0;i<n;++i)margin[i]=p-2*f[i];
  if(margin[0]<=0)return;
  ++eligible;
  auto S=safe(P);
  std::array<int,32> h{};
  for(int s=z;s>=0;--s){
   each(over[s],[&](int t){h[s]=std::max(h[s],h[t]);});
   h[s]+=bool(P&bit(s));
  }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   int s=0, b=(1<<i)|(1<<j);
   each(S,[&](int t){if(!(t&b))s|=t;});
   if(f[i]+f[j]-p>pc(s)&&h[s]>=4){++pairs;return;}
  }
  for(int i=0;i<n;i++)if(margin[i]>0){
   bool yes=true;
   for(int j=0;j<n;j++)if(i!=j&&-margin[j]<margin[i])yes=false;
   if(yes){++repair;return;}
  }
  if(n==5){
   for(int i=0;i<5;i++){
    auto e=score(z^(1<<i),S,h,margin);
    if(e.bounded&&e.E<=4&&8*(4-e.E)-e.A>e.D){++weighted;return;}
   }
   // Verify the claimed equality orbit by missing traces, then independently
   // verify the entire list of negative safe traces and their chain heights.
   auto M=full^P;
   for(int i=0;i<5;++i)for(int j=0;j<5;++j)for(int k=j+1;k<5;++k){
    if(i==j||i==k)continue;
    int x=1<<i,J=z^x;
    if(M!=(bit(x)|bit(x|(1<<j))|bit(x|(1<<k))))continue;
    auto e=score(J,S,h,margin);
    assert(p==29&&f[i]==13&&f[j]==15&&f[k]==15);
    assert(e.bounded&&e.D==-8&&e.A==8&&e.E==4);
    Mask E5=0,E4=0;
    for(int y=0;y<5;++y)if(y!=i){
     E5|=bit(1<<y);
     if(y!=j&&y!=k){assert(f[y]==16);E4|=bit(x|(1<<y));}
    }
    Mask A=0,B=0;
    each(S,[&](int s){
     if(2*pc(s&J)>=4)return;
     if(h[s]==5){assert(pc(s&J)==1);A|=bit(s);}
     if(h[s]==4){assert(pc(s&J)==1);B|=bit(s);}
    });
    assert(A==E5&&B==E4&&pc(A)==4&&pc(B)==2);
    ++equality;
    return;
   }
  }
  survivors.push_back(P);
 }
 void dfs(size_t i,Mask P){
  if(i==optional.size()){analyze(P);return;}
  int t=optional[i];
  dfs(i+1,P);
  bool pass=true;
  each(P,[&](int s){int u=s|t;if(u!=t&&!(P&bit(u)))pass=false;});
  if(pass)dfs(i+1,P|bit(t));
 }
 void check(){
  dfs(0,forced);
  std::cout<<n<<" isolates: union closed="<<families<<" eligible="<<eligible
    <<" pair exclusions="<<pairs<<" repair="<<repair
    <<" weighted="<<weighted<<" equality="<<equality<<" survivors="<<survivors.size()<<"\n";
  if(n==4){assert(eligible==106&&pairs==105&&repair==1&&survivors.empty());return;}
  assert(families==1405050&&eligible==147359&&pairs==146289&&repair==739&&weighted==317&&equality==6);
  unsigned form1=0,form2=0;
  for(Mask P:survivors){
   Mask M=full^P;
   int j1=0,j2=0;
   for(int y=1;y<5;++y){
    Mask pair=bit(1|(1<<y)), sx=bit(1), sy=bit(1<<y);
    if(M==(sx|sy|pair))++j1;
    if(M==(sx|pair))++j2;
   }
   assert(j1+j2==1);
   form1+=j1;form2+=j2;
   std::cout<<"  form="<<(j1?1:2)<<" missing bitmasks:";
   each(M,[&](int s){std::cout<<" "<<s;});
   std::cout<<"; frequencies:";
   for(int i=0;i<n;i++){int f=0;each(P,[&](int s){f+=bool(s&(1<<i));});std::cout<<" "<<f;}
   std::cout<<"\n";
  }
  assert(form1==4&&form2==4);
 }
};
int main(){Census(4).check(); Census(5).check();}
