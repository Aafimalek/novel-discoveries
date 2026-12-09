// Replay the middle and long distance bound on both full words for small heights.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

std::vector<int> full_word(int h, int even) {
    const int k = 2*h + 1 + even, center = h+1;
    std::vector<int> gaps;
    for (int a=h-1+even; a>=1; --a) {
        if (!even) gaps.push_back(center);
        for (int j=1; j<=a-even; ++j)
            gaps.insert(gaps.end(), {center+a, center+even-j, center+a, center+j});
        if (even) gaps.insert(gaps.end(), {center+a, center+1-a, center+a});
    }
    if (!even) gaps.push_back(center);
    gaps.insert(gaps.end(), k-1, k);
    return gaps;
}

// At the few distances where the full-word estimate is too coarse, count on
// the actual rotated prefix, including both padded ends.
bool verify_prefixes(const std::vector<int>& full, int k, int even,
                     const std::vector<int>& distances) {
    for (int t=1; t<k; ++t) {
        const int b=(k-1)*(k-2)/2+t;
        const int cut=t>=2 ? b-1 : (even ? 0 : 2*(k-3));
        std::vector<int> holes;
        int sum=0;
        for (int i=0; i<b; ++i) {
            sum += full[(cut+i)%b];
            if (i+1<b) holes.push_back(sum-1);
        }
        const int diameter=sum-2;
        for (int d : distances) {
            if (d>2*b) continue;
            int pairs=0;
            size_t j=0;
            for (int x : holes) {
                while (j<holes.size() && holes[j]<x+d) ++j;
                if (j<holes.size() && holes[j]==x+d) ++pairs;
            }
            const int left=std::lower_bound(holes.begin(),holes.end(),d)-holes.begin();
            const int right=holes.end()-std::upper_bound(holes.begin(),holes.end(),diameter-d);
            if (pairs+left+right+3>d-1) {
                std::cerr << "Failed prefix b=" << b << " d=" << d << '\n';
                return false;
            }
        }
    }
    return true;
}

bool verify(int h, int even) {
    const auto gaps = full_word(h, even);
    const int k = 2*h+1+even, limit = k*(k-1);
    if (2*int(gaps.size()) != limit) std::abort();
    std::vector<int> marks{0}, counts(limit+1);
    for (int gap : gaps) marks.push_back(marks.back() + gap);
    for (size_t i=0; i<marks.size(); ++i) {
        for (size_t j=i+1; j<marks.size(); ++j) {
            const int d=marks[j]-marks[i];
            if (d>limit) break;
            ++counts[d];
        }
    }
    std::vector<int> exceptions;
    for (int d=3*h+1; d<=limit; ++d)
        if (counts[d]+3*(d/h+2)+4>d-1) exceptions.push_back(d);
    return exceptions.empty() || verify_prefixes(gaps,k,even,exceptions);
}

int main() {
    bool ok=true;
    for (int h=16; h<=215; ++h)
        for (int even=0; even<=1; ++even)
            if (!verify(h,even)) ok=false;
    if (ok) std::cout << "Verified both parities and every prefix for heights 16..215.\n";
    return ok ? 0 : 1;
}
