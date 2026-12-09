// Independent finite audit: generate row coordinates from the four progressions
// of Williams's Lemma 4. Accumulate differences by index lag, not by start.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::vector<int>;

Word coordinates(int h, int e) {
    const int H=h+1, k=2*h+1+e;
    Word marks;
    int origin=0;
    for (int a=h-1+e; a>0; --a) {
        if (!e) { marks.push_back(origin); origin+=H; }
        const int step=4*H+2*a+e;
        for (int j=0; j<a; ++j) {
            const int base=origin+j*step;
            marks.push_back(base);
            marks.push_back(base+H+a);
            marks.push_back(base+2*H+a+e-1-j);
            if (j+1<a || !e) marks.push_back(base+3*H+2*a+e-1-j);
        }
        origin+=a*step;
        if (e) origin-=H+a; // truncated final block omits its fourth gap
    }
    if (!e) { marks.push_back(origin); origin+=H; }
    for (int i=0; i<k; ++i) marks.push_back(origin+i*k);
    if (int(marks.size())!=1+k*(k-1)/2 || marks.back()!=(k*k*k-k)/3)
        throw std::runtime_error("coordinate endpoints");
    Word inventory(k+1);
    for (size_t i=1; i<marks.size(); ++i) {
        const int gap=marks[i]-marks[i-1];
        if (gap<2 || gap>k) throw std::runtime_error("invalid gap");
        ++inventory[gap];
        if (i>=2 && marks[i]-marks[i-2]<k+1) throw std::runtime_error("lag bound");
    }
    for (int i=2; i<=k; ++i)
        if (inventory[i]!=i-1) throw std::runtime_error("wrong gap inventory");
    return marks;
}

void audit_prefix(const Word& marks, int h, int e, int t, const Word& disputed) {
    const int k=2*h+1+e, b=(k-1)*(k-2)/2+t, circle=marks[b], diameter=circle-2;
    const int cut=t>1 ? b-1 : (e ? 0 : 2*(k-3));
    // Translate the existing circular marks. Discard the cut itself and both
    // virtual endpoint positions. The other b-1 positions give actual holes.
    std::vector<bool> hole(diameter+1);
    Word holes;
    for (int i=0; i<b; ++i) if (i!=cut) {
        int pos=(marks[i]+circle-marks[cut])%circle-1;
        if (pos<=0 || pos>=diameter || hole[pos]) throw std::runtime_error("invalid translated hole");
        hole[pos]=true;
        holes.push_back(pos);
    }
    for (int d : disputed) if (d<=2*b) {
        int burden=0;
        for (int x : holes) {
            if (x<d) ++burden;
            if (x+d>diameter) ++burden;
            else if (hole[x+d]) ++burden;
        }
        if (burden+4>d) throw std::runtime_error("insufficient prefix margin");
    }
}

int main() {
    long long prefixDistanceChecks=0, distances=0;
    for (int h=16; h<=215; ++h) for (int e : {0,1}) {
        const Word marks=coordinates(h,e);
        const int k=2*h+1+e, n=int(marks.size()), limit=2*(n-1);
        Word count(limit+1);
        // Every two moves advance by >= k+1, so no larger lag fits.
        for (int lag=1; lag<=2*(limit/(k+1))+1; ++lag) {
            for (int i=lag; i<n; ++i) {
                const int d=marks[i]-marks[i-lag];
                if (d<=limit) ++count[d];
            }
        }
        Word disputed;
        for (int d=3*h+1; d<=limit; ++d) {
            ++distances;
            if (count[d]+3*(d/h+2)+4>d-1) disputed.push_back(d);
        }
        if (!disputed.empty()) for (int t=1; t<k; ++t) {
            audit_prefix(marks,h,e,t,disputed);
            const int b=(k-1)*(k-2)/2+t;
            prefixDistanceChecks+=std::upper_bound(disputed.begin(),disputed.end(),2*b)-disputed.begin();
        }
    }
    std::cout << "Independent coordinate replay: " << distances
              << " full-word distances, " << prefixDistanceChecks << " direct prefix-distance checks.\n";
}
