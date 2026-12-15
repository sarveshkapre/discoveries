#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using N=uint64_t;
constexpr int m=53, h=12, b=211, g=m*h;
constexpr N low=(N(1)<<m)-1;
using A=array<N,h>;

struct Group {
    int kind;
    int mul[h][h]{};
    int add[g][g]{};
    int x[g]{}, y[g]{};
    explicit Group(int k):kind(k) {
        if (k<0 || k>1) throw runtime_error("bad group");
        for(int i=0;i<h;++i) for(int j=0;j<h;++j)
            mul[i][j]=k==0?(i+j)%12 : 4*((i/4+j/4)%3)+((i^j)&3);
        for(int i=0;i<g;++i) {x[i]=i%m;y[i]=i/m;}
        for(int i=0;i<g;++i) for(int j=0;j<g;++j)
            add[i][j]=mul[y[i]][y[j]]*m+(x[i]+x[j])%m;
    }
};
struct Block {
    int p;
    vector<int> first, extra;
    N count=0;
    explicit Block(int p0):p(p0){}
};
static vector<Block> setup() {
    vector<Block> blocks;
    int largest[b+1]={};
    for (int i=2;i<=b;i++) if (!largest[i]) {
        blocks.emplace_back(i);
        for(int j=i;j<=b;j+=i) largest[j]=i;
    }
    for(auto &q:blocks) for(int i=2;i<=b;i++) if(largest[i]==q.p) {
        if((i/q.p)%q.p==0) q.extra.push_back(i);
        else q.first.push_back(i/q.p);
    }
    return blocks;
}
static N rotr(N a, int r) {return (a>>r)|((a<<(m-r))&low);}
struct Search:Group {
    int d, neg=0, two, stop;
    vector<Block> blocks=setup();
    int val[b+1]{}, w[b+1]{};
    A del[g]{};
    Search(int k,int d_,int e,int w2,int stop_): Group(k),d(d_),two(w2),stop(stop_) {
        if(d<=0||d>=g||two<0||two>=g||stop<3||stop>67)throw runtime_error("parameters");
        while(add[d][neg]) ++neg;
        if(e<=0 || e>=g || e==d) throw runtime_error("second gap");
        int f=0;
        while(add[e][f])++f;
        for(int i=0;i<g;i++) for(int j:{i,add[i][d],add[i][neg],add[i][e],add[i][f],
            add[add[i][d]][f],add[add[i][e]][neg]})
            del[i][y[j]]|=N(1)<<x[j];
    }
    void remove(int v,A &a) const {
        for(int j=0;j<h;j++) a[j]&=~del[v][j];
    }
    bool put(int z,const Block &q, A &a) {
        for(int u:q.first) {
            int v=add[z][val[u]];
            val[q.p*u]=v;
            remove(v,a);
        }
        for(int u:q.extra) {
            int v=add[z][val[u/q.p]];
            if(((a[y[v]]>>x[v])&1)==0)return false;
            val[u]=v;
            remove(v,a);
        }
        return true;
    }
    bool visit(int i, const A &a, int begin=0) {
        Block &q=blocks[i];
        int p=q.p;
        for(int j=begin/m;j<h;j++) {
            N candidates=a[j];
            if(j==begin/m)candidates&=low<<(begin%m);
            for(int r:q.first) {
                if (!candidates) break;
                if (r!=1) {
                    const int v=val[r];
                    candidates&=rotr(a[mul[j][y[v]]],x[v]);
                }
            }
            while(candidates) {
                int z=j*m+__builtin_ctzll(candidates);
                candidates&=candidates-1;
                A next=a;
                if(!put(z,q,next))continue;
                ++q.count;
                w[p]=z;
                if(p>=stop)return true;
                if(visit(i+1,next,(p>=17 && b/p==b/blocks[i+1].p)?z+1:0))return true;
            }
        }
        return false;
    }
    bool run(int e) {
        A avail;
        avail.fill(low);
        remove(0,avail);
        w[2]=two;
        bool ok=((avail[y[two]]>>x[two])&1) && put(two,blocks[0],avail) && visit(1,avail);
        cout<<kind<<" "<<d<<" "<<e<<" "<<two<<" "<<ok;
        for(const auto &v:blocks)if(v.p>2 && v.p<=stop)cout<<" "<<v.count;
        cout<<endl;
        if(ok){
            cerr<<"survivor "<<kind<<" "<<d<<" "<<e<<" "<<two;
            for(const auto &v:blocks)if(v.p<=stop)cerr<<" "<<v.p<<"="<<w[v.p];
            cerr<<endl;
        }
        return ok;
    }
};

int main(int argc,char**argv) {
    int part=0,stride=1;
    if(argc==3) {part=atoi(argv[1]);stride=atoi(argv[2]);}
    if(part<0||part>=stride || !(argc==1 || argc==3))throw runtime_error("usage: triples [part stride]");
    int k,d,e,t,count=0,tried=0,n=0;
    while(cin>>k>>d>>e>>t){
        if(count++%stride!=part)continue;
        Search search(k,d,e,t,67);
        n+=search.run(e);
        ++tried;
    }
    if (!cin.eof() || tried==0) throw runtime_error("bad input");
    cerr<<"jobs "<<tried<<" survivors "<<n<<endl;
    return n?1:0;
}
