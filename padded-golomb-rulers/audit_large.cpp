#include <algorithm>
#include <iostream>
#include <vector>
#include <stdexcept>

static void check(int b, int M, const std::vector<int>& holes, int extra) {
  const int G=M-2*b+2, limit=2*b;
  if (holes.size()!=static_cast<size_t>(b-1+extra) || holes.front()<=0 ||
      holes.back()>=M || std::adjacent_find(holes.begin(),holes.end(),std::greater_equal<int>{})!=holes.end())
      throw std::runtime_error("hole size, order, or boundary");
  std::vector<int> freq(limit+1);
  // Add each pair at its exact distance, independently of the paper's event decomposition.
  for (size_t i=0;i<holes.size();++i)
    for(size_t j=i+1;j<holes.size() && holes[j]-holes[i]<=limit;++j)
      ++freq[holes[j]-holes[i]];
  size_t L=0,R=holes.size();
  for(int d=1;d<=limit;++d){
    while(L<holes.size() && holes[L]<d) ++L;
    while(R>0 && holes[R-1]>M-d) --R;
    // Full-interval count, minus both incidences for each hole, with corrections.
    int marks=M+1-d-2*static_cast<int>(holes.size())+
      static_cast<int>(L+holes.size()-R)+freq[d];
    if (marks>G-extra) throw std::runtime_error("distance cap failed");
  }
  if (M+1-(limit+1)>G-extra) throw std::runtime_error("large distance");
}
int main(){
  int b,M,g,dropped,n=0;
  while(std::cin>>b>>M>>g>>dropped){
    int remain=b,W=0;
    for(int d=2;remain>0;++d){
      int take=std::min(remain,d-1);
      remain-=take; W+=take*d;
    }
    if(W-2!=M || M-2*b+2!=g) throw std::runtime_error("formula");
    std::vector<int> holes(b-1);
    for(int& x:holes) if(!(std::cin>>x)) throw std::runtime_error("input");
    check(b,M,holes,0);
    holes.insert(std::lower_bound(holes.begin(),holes.end(),dropped),dropped);
    check(b,M,holes,1);
    ++n;
    std::cout<<"Verified b="<<b<<" g="<<g<<" duo\n";
  }
  std::cout<<"Sampled "<<n<<" pairs of exact witnesses.\n";
}
