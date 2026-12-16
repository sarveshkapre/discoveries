// Count labeled linear spaces by adding points, independently of design.cpp.
// Only blocks with at least three points are stored in a Core.
// Build with C++17 and support for unsigned __int128.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace addpoints {
using namespace std;
using u64=uint64_t;
using i64=int64_t;
using Big=unsigned __int128;
constexpr int N=11, L=1<<N;
using Bit=uint16_t;
using Core=vector<Bit>;
int least(int x) { return __builtin_ctz(unsigned(x)); }
int count(int x) { return __builtin_popcount(unsigned(x)); }
int singleton(int i) { return 1<<i; }
void check(bool x) { if(!x)throw runtime_error("check failed"); }
string show(Big x) {
    string s;
    do { s+=char('0'+x%10); x/=10; } while(x);
    reverse(s.begin(),s.end());
    return s;
}

// This value is an invariant filter only. A full incidence comparison
// is always required to identify an existing class.
u64 mix(u64 x) {
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    x=(x^(x>>31))*0xbf58476d1ce4e5b9ULL;
    return x^(x>>30);
}
struct Incidence {
    Bit through[N][N]{};
    u64 color[N]{};
    u64 key=0;

    Incidence(int n,const Core &a) {
        for(int b:a) {
            check(count(b)>=3 && b<(1<<n));
            for(int u=b;u;u&=u-1) {
                int i=least(u);
                color[i]+=u64(1)<<(4*count(b));
                for(int v=u&(u-1);v;v&=v-1) {
                    int j=least(v);
                    check(!through[i][j]);
                    through[i][j]=through[j][i]=b;
                }
            }
        }
        for(int r=0;r<3;r++) {
            u64 update[N]{};
            for(int b:a) {
                u64 sum=count(b);
                for(int u=b;u;u&=u-1)sum+=mix(color[least(u)]);
                u64 k=mix(sum);
                for(int u=b;u;u&=u-1)update[least(u)]+=k;
            }
            for(int i=0;i<n;i++)color[i]=mix(color[i]+update[i]);
        }
        for(int i=0;i<n;i++)key+=mix(color[i]);
    }
};

// Assign one source point at a time. Each already assigned pair cuts
// the candidates for all other points into those on and off its line.
// A completed map therefore preserves all collinear triples both ways.
bool same(int n,const Incidence &a,const Incidence &b) {
    using Options=array<Bit,N>;
    Options image{};
    for(int i=0;i<n;i++) {
        for(int j=0;j<n;j++)if(a.color[i]==b.color[j])image[i]|=singleton(j);
        if(!image[i])return false;
    }
    auto match=[&](auto &&rec,int unseen,const Options &current)->bool {
        if(!unseen)return true;
        int p=least(unseen);
        for(int x=unseen;x;x&=x-1) {
            int i=least(x);
            if(count(current[i])<count(current[p]))p=i;
        }
        int after=unseen^singleton(p);
        for(int opts=current[p];opts;opts&=opts-1) {
            int q=least(opts);
            Options next=current;
            next[p]=singleton(q);
            bool ok=true;
            for(int v=after;v;v&=v-1) {
                int j=least(v);
                next[j]&=~singleton(q);
                if(!next[j]) {ok=false;break;}
            }
            if(!ok)continue;
            for(int v=((1<<n)-1)^unseen;v;v&=v-1) {
                int i=least(v), j=least(current[i]);
                int src=a.through[p][i],dst=b.through[q][j];
                if(count(src)!=count(dst)) {ok=false;break;}
                if(!src)continue;
                for(int z=after;z;z&=z-1) {
                    int h=least(z);
                    next[h]&=(src&singleton(h)) ? dst : ~dst;
                    if(!next[h]) {ok=false;break;}
                }
                if(!ok)break;
            }
            if(ok && rec(rec,after,next))return true;
        }
        return false;
    };
    return match(match,(1<<n)-1,image);
}

struct Entry {
    Core lines;
    Incidence graph;
    u64 mass;
};
struct Classes {
    vector<Entry> list;
    unordered_map<u64,vector<int>> buckets;
    void add(int n,const Core &a,u64 weight) {
        Incidence x(n,a);
        auto &indices=buckets[x.key];
        for(int i:indices)if(same(n,x,list[i].graph)) {
            list[i].mass+=weight;
            return;
        }
        indices.push_back(int(list.size()));
        list.push_back({a,x,weight});
    }
};

// The index of an original large block, or -1 for a two-point block.
struct Block { int mask,index; };
struct Full {
    int n,all;
    vector<Block> at[N];
    explicit Full(int k,const Entry &v):n(k),all((1<<k)-1) {
        for(int e=0;e<int(v.lines.size());e++) {
            int b=v.lines[e];
            at[least(b)].push_back({b,e});
        }
        for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)
            if(!v.graph.through[i][j])at[i].push_back({singleton(i)|singleton(j),-1});
    }

    // Generate all matchings of the full design. Attach point n to
    // each selected line. Unrepresented pairs are still implicit.
    u64 addOne(const Entry &parent,Classes &target) const {
        check(n<N);
        Core child=parent.lines;
        u64 total=0;
        auto visit=[&](auto &&rec,int free)->void {
            if(!free) {
                target.add(n+1,child,parent.mass);
                ++total;
                return;
            }
            int i=least(free);
            rec(rec,free^singleton(i));
            for(auto [b,e]:at[i])if((b&free)==b) {
                if(e<0)child.push_back(b|singleton(n));
                else child[e]=b|singleton(n);
                rec(rec,free^b);
                if(e<0)child.pop_back();
                else child[e]=b;
            }
        };
        visit(visit,all);
        return total;
    }

    // M counts matchings of lines inside S. E counts signed perfect
    // matchings inside S, with sign (-1)^size. Neither uses point labels
    // outside S. The empty matching has weight one in both counts.
    pair<i64,i64> extensions() const {
        i64 M[L],E[L],sq[L];
        M[0]=E[0]=sq[0]=1;
        for(int S=1;S<=all;S++) {
            int v=least(S);
            i64 m=M[S^singleton(v)],e=0;
            for(auto line:at[v])if((line.mask&S)==line.mask) {
                m+=M[S^line.mask];
                e-=E[S^line.mask];
            }
            M[S]=m; E[S]=e; sq[S]=m*m;
            check(m>=1 && m<=35696 && -m<=e && e<=m);
        }
        // Inclusion-exclusion for two matchings sharing no line.
        auto P=[&](int S) {
            i64 total=0;
            for(int t=S;t;t=(t-1)&S)total+=E[t]*sq[S^t];
            total+=sq[S];
            check(total>0 && total<=sq[S]);
            return total;
        };
        // The line through both new points contains zero old points,
        // one old point, or all old points of one existing line.
        i64 two=P(all);
        for(int i=0;i<n;i++) {
            two+=P(all^singleton(i));
            for(auto line:at[i])two+=P(all^line.mask);
        }
        check(two>=M[all] && two<=M[all]*140152);
        return {M[all],two};
    }
};
void run() {
    Classes current;
    current.add(0,{},1);
    vector<Big> direct(N+3),one(N+3),two(N+3);
    for(int n=0;n<=N;n++) {
        Classes following;
        for(const Entry &e:current.list) {
            Full design(n,e);
            auto [m,t]=design.extensions();
            direct[n]+=e.mass;
            one[n+1]+=Big(e.mass)*m;
            two[n+2]+=Big(e.mass)*t;
            if(n<N)check(design.addOne(e,following)==u64(m));
        }
        if(n>=1)check(direct[n]==one[n]);
        if(n>=2)check(direct[n]==two[n]);
        cout<<n<<" "<<current.list.size()<<" "<<show(direct[n])<<" "
            <<show(one[n+1])<<" "<<show(two[n+2])<<endl;
        current=std::move(following);
    }
    check(one[N+1]==two[N+1]);
}
}
int main() {
    addpoints::run();
    return std::cout.good()?0:1;
}
