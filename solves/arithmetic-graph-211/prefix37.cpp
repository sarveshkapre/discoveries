// Independent enumeration of initial prime blocks in the 211 problem.
// Use only successive prime extensions. No tests on the unassigned labels.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

constexpr int B=211, limit=67;
using Row=array<int,B+1>;
struct Block {
    int p;
    // x = r * p^e, r coprime to p and with all prime factors less than p.
    struct Entry { int x, r, e; };
    vector<Entry> rows;
    uint64_t hits=0;
};
template<int C> struct Run {
    bool split;
    int w,record=0;
    Row val{}, used{}, weight{}, witness{};
    array<Row,C> plus{};
    vector<Block> blocks;

    Run(bool s,int a) : split(s),w(a) {
        for (int x=0;x<C;x++) for (int y=0;y<C;y++)
            plus[x][y]=s ? ((x&3)^(y&3))+4*((x/4+y/4)%53) : (x+y)%C;
        for (int q=2;q<=limit;++q) {
            bool prime=true;
            for (int k=2;k*k<=q;++k) if (q%k==0) prime=false;
            if (prime) blocks.push_back(Block{q,{}});
        }
        for (int x=2;x<=B;++x) {
            int left=x;
            for (auto &b:blocks) {
                int e=0;
                while (left%b.p==0) { left/=b.p; ++e; }
                if (left==1) {
                    int r=x;
                    for (int i=0;i<e;++i) r/=b.p;
                    b.rows.push_back({x,r,e});
                    break;
                }
            }
        }
        used[0]=1;
    }
    void visit(size_t i) {
        if (i==blocks.size()) throw runtime_error("more primes needed");
        auto &b=blocks[i];
        const int p=b.p;
        for (int u=i?0:w;u<(i?C:w+1);++u) {
            int filled=0;
            for (auto item:b.rows) {
                int z=val[item.r];
                for (int j=0;j<item.e;++j) z=plus[z][u];
                if (used[z]) break;
                used[z]=1;
                val[item.x]=z;
                ++filled;
            }
            if (filled==int(b.rows.size())) {
                ++b.hits;
                weight[p]=u;
                if (p>record) {record=p;witness=weight;}
                visit(i+1);
            }
            while (filled>0) used[val[b.rows[--filled].x]]=0;
        }
    }
    void output() {
        cout<<"order "<<C<<" group "<<(split?"split":"cyclic")<<" w "<<w<<"\n";
        int labels=1;
        for (auto &b:blocks) {
            labels+=b.rows.size();
            cout<<b.p<<" "<<labels<<" "<<b.hits<<"\n";
            if (!b.hits) break;
        }
        cout<<"witness";
        for (auto &b:blocks) if (b.p<=record) cout<<" "<<witness[b.p];
        cout<<endl;
    }
};
int main() {
    Run<211> single(false,1);
    single.visit(0);
    single.output();
    for(int i=0;i<5;++i) {
        Run<212> r(i>2,Row{1,2,4,4,5}[i]);
        r.visit(0);
        r.output();
    }
}
