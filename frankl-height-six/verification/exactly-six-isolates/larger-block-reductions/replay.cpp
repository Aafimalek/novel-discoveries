#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

struct Nonpair {unsigned v; uint32_t used;};
struct Anchor {int p,q,b,m,slack; std::array<int,28> exterior{}; int e=0;};
int C(int n){ return n*(n-1)/2; }
int H(int n){ return 1+n+C(n); }

struct Census {
    int k;
    std::vector<unsigned> pairs;
    std::vector<Nonpair> nonpairs;
    std::vector<unsigned> chosen;
    std::array<unsigned long long,15> failure{};
    unsigned long long survivors=0, fc=0;
    explicit Census(int n):k(n){
        int id[8][8]{};
        for(int i=0;i<k;++i)for(int j=i+1;j<k;++j){
            id[i][j]=static_cast<int>(pairs.size());
            pairs.push_back((1u<<i)|(1u<<j));
        }
        for(unsigned block=1;block<(1u<<k);++block){
            if(__builtin_popcount(block)<3)continue;
            uint32_t covered=0;
            for(int i=0;i<k;++i)for(int j=i+1;j<k;++j)
                if((block&(1u<<i))&&(block&(1u<<j)))covered|=1u<<id[i][j];
            nonpairs.push_back({block,covered});
        }
    }
    int evaluate(uint32_t occupied)const{
        std::vector<unsigned> blocks=chosen;
        for(unsigned i=0;i<pairs.size();++i)
            if(!(occupied&(1u<<i))) blocks.push_back(pairs[i]);
        std::vector<Anchor> anchors;
        for(int p=0;p<k;++p)for(int q=p+1;q<k;++q){
            unsigned pq=(1u<<p)|(1u<<q);
            int b=-1;
            for(unsigned i=0;i<blocks.size();++i) if((blocks[i]&pq)==pq){
                assert(b==-1);
                b=static_cast<int>(i);
            }
            assert(b>=0);
            unsigned omit=blocks[b];
            std::array<unsigned,8> connected{};
            for(int i=0;i<k;++i) connected[i]=1u<<i;
            for(unsigned T: chosen) if(T!=omit && (T&pq)){
                const unsigned exterior=T&~pq;
                assert(__builtin_popcount(exterior)>=2 && !(exterior&omit));
                int i=__builtin_ctz(exterior);
                unsigned mates=exterior&~(1u<<i);
                connected[i]|=mates;
                while(mates){int j=__builtin_ctz(mates);mates^=1u<<j;connected[j]|=1u<<i;}
            }
            unsigned unseen=((1u<<k)-1)&~omit;
            int m=6;
            while(unseen){
                ++m;
                unsigned pending=unseen&-unseen;
                unseen^=pending;
                while(pending){
                    int j=__builtin_ctz(pending);
                    pending^=1u<<j;
                    unsigned next=connected[j]&unseen;
                    pending|=next; unseen^=next;
                }
            }
            Anchor a{p,q,b,m,0};
            for(unsigned j=0;j<blocks.size();++j) if(!(blocks[j]&pq))
                a.exterior[a.e++]=static_cast<int>(j);
            a.slack=H(m)-(3*k+5+a.e);
            anchors.push_back(a);
        }
        std::array<int,28> lower{};
        for(int round=0;round<=6*static_cast<int>(blocks.size());++round){
            std::array<int,8> largest{},second{},mixed{};
            for(unsigned j=0;j<blocks.size();++j)
                for(int r=0;r<k;++r) if(blocks[j]&(1u<<r)){
                    int x=lower[j];
                    if(x>=largest[r]) {second[r]=largest[r];largest[r]=x;}
                    else second[r]=std::max(second[r],x);
                }
            for(int r=0;r<k;++r) mixed[r]=std::max(0,largest[r]+second[r]-6);
            auto next=lower;
            for(const Anchor &a:anchors){
                int residual=a.slack;
                for(int j=0;j<a.e;++j) residual-=lower[a.exterior[j]];
                for(int r=0;r<k;++r) if(r!=a.p&&r!=a.q) residual-=mixed[r];
                if(residual<0)return round;
                int atoms=0;
                while(atoms<a.m && C(a.m)-C(atoms)>residual)++atoms;
                next[a.b]=std::max(next[a.b],6-a.m+atoms);
            }
            if(next==lower)return -1;
            lower=next;
        }
        assert(false); return -1;
    }
    void visit(unsigned start,uint32_t occupied,bool hasLarge){
        if(hasLarge){
            unsigned full=(1u<<k)-1;
            if(std::find(chosen.begin(),chosen.end(),full)!=chosen.end()){
                assert(chosen.size()==1); ++fc;
            } else {
                int r=evaluate(occupied);
                if(r<0)++survivors;else{assert(r<static_cast<int>(failure.size()));++failure[r];}
            }
        }
        for(unsigned j=start;j<nonpairs.size();++j) if(!(nonpairs[j].used&occupied)){
            chosen.push_back(nonpairs[j].v);
            visit(j+1,occupied|nonpairs[j].used,hasLarge||__builtin_popcount(nonpairs[j].v)>=4);
            chosen.pop_back();
        }
    }
};
int main(){
    const std::array<int,5> counts{1,6,82,2794,201462};
    for(int k=4;k<=8;++k){
        Census s(k);s.visit(0,0,false);
        unsigned long long total=s.survivors+s.fc;
        for(auto n:s.failure)total+=n;
        assert(total==static_cast<unsigned long long>(counts[k-4])&&s.survivors==0&&s.fc==1);
        std::cout<<"k="<<k<<" checked="<<total<<" survivors="<<s.survivors<<" fc-boundary="<<s.fc;
        for(unsigned j=0;j<s.failure.size();++j) if(s.failure[j])
            std::cout<<" round"<<j<<'='<<s.failure[j];
        std::cout<<'\n';
    }
}
