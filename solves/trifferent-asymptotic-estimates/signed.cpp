// Count non-rainbow triples directly in F_3, simultaneously for every
// labeled choice of signed columns (with no multiplicities), k=1,...,5.
// Run with assertions enabled. The largest integer comparison fits in
// 128 bits since (7^5)^2 * 9^25 < 2^109.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Keep assertions enabled."
#endif

using Count = unsigned __int128;
Count power(Count x, int k) {
    Count y=1;
    for (int j=0;j<k;j++) y*=x;
    return y;
}

bool safe(int x,int y) { return !(x%3 && y%3 && (x-y)%3); }

void test(int k) {
    std::vector<std::pair<int,int>> pairs;
    for (int i=0;i<k;i++) for (int j=0;j<i;j++) pairs.emplace_back(i,j);
    int cols=int(2*pairs.size()), limit=1<<cols;
    std::vector<int> counts(limit);
    for (int code=0;code<int(power(9,k));code++) {
        int a[5],b[5],rem=code;
        bool pass=true;
        for (int i=0;i<k;i++) {
            a[i]=rem%3; b[i]=(rem/3)%3; rem/=9;
            if (!safe(a[i],b[i])) pass=false;
        }
        if (!pass) continue;
        int mask=0,bit=1;
        for (auto [i,j]:pairs) for (int t:{1,2}) {
            if (safe(a[i]+t*a[j],b[i]+t*b[j])) mask|=bit;
            bit*=2;
        }
        counts[mask]++;
    }
    for (int bit=1;bit<limit;bit*=2)
        for (int m=0;m<limit;m++) if (!(m&bit)) counts[m]+=counts[m|bit];
    assert(counts[0]==power(7,k));
    int tight=0;
    for (int m=0;m<limit;m++) {
        int deg[5]={},n=k;
        bool doubled=true;
        for (int j=0;j<int(pairs.size());j++) {
            int edge=(m>>(2*j))&3;
            if (!edge) continue;
            if (edge!=3) doubled=false;
            n+=1+(edge==3);
            deg[pairs[j].first]++;
            deg[pairs[j].second]++;
        }
        for (int j=0;j<k;j++) if (deg[j]!=1) doubled=false;
        Count lhs=Count(counts[m])*counts[m]*power(9,n);
        Count rhs=power(5,n)*power(9,2*k);
        assert(lhs>=rhs && (lhs==rhs)==doubled);
        tight+=(lhs==rhs);
    }
    std::cout<<"dimension "<<k<<": "<<limit<<" signed graphs, "<<tight<<" tight\n";
}
int main() {
    for (int k=1;k<=5;k++) test(k);
}
