// Independent audit of the exact 32-point witness via convex hull sizes only.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

struct Point {
    int64_t x,y;
};

__int128 orient(Point a,Point b,Point c) {
    return (__int128(b.x)-a.x)*(__int128(c.y)-a.y)
         - (__int128(b.y)-a.y)*(__int128(c.x)-a.x);
}

int hull(std::array<Point,7> const& v,int n) {
    std::array<Point,15> st;
    int m=0;
    for (int i=0;i<n;i++){
        while(m>=2 && orient(st[m-2],st[m-1],v[i])<=0) --m;
        st[m++]=v[i];
    }
    int bottom=m;
    for (int i=n-2;i>=0;i--){
        while(m>bottom && orient(st[m-2],st[m-1],v[i])<=0) --m;
        st[m++]=v[i];
    }
    return m-1;
}

std::pair<uint64_t,uint64_t> verify_size(std::vector<Point> const& p,int target) {
    std::array<Point,7> sub;
    uint64_t cases=0,convex=0;
    auto rec=[&](auto&& self,int depth,int first)->void{
        if(depth==target){
            ++cases;
            convex += hull(sub,target)==target;
            return;
        }
        for(int i=first;i<=static_cast<int>(p.size())-(target-depth);i++){
            sub[depth]=p[i];
            self(self,depth+1,i+1);
        }
    };
    rec(rec,0,0);
    std::cout << "size " << target << ": " << cases << " checked, " << convex << " convex\n";
    return {cases,convex};
}

int main(int argc,char** argv){
    if(argc!=2 && argc!=3) return 2;
    std::ifstream in(argv[1]);
    std::string line;
    std::getline(in,line);
    if (!line.empty() && line.back()=='\r') line.pop_back();
    assert(line=="x,y");
    std::vector<Point> p;
    while(std::getline(in,line)){
        auto pos=line.find(',');
        assert(pos!=std::string::npos);
        p.push_back({std::stoll(line.substr(0,pos)),std::stoll(line.substr(pos+1))});
    }
    assert(p.size()==32);
    if (argc==3) {
        int removed=std::stoi(argv[2]);
        if (removed<0 || removed>=32) return 2;
        p.erase(p.begin()+removed);
    }
    const int n=static_cast<int>(p.size());
    for(int i=0;i<n-1;i++) assert(p[i].x<p[i+1].x);
    int triples=0;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++){
        assert(orient(p[i],p[j],p[k])!=0);
        ++triples;
    }
    std::cout << triples << " noncollinear triples\n";
    if (argc==3) verify_size(p,5);
    auto [cases6,convex6]=verify_size(p,6);
    auto [cases7,convex7]=verify_size(p,7);
    if (argc==2) {
        assert(cases6==906192 && convex6==39648);
        assert(cases7==3365856 && convex7==0);
    }
}
