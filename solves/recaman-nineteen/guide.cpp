// Search for a guide to the 1/19 bound. This generator is outside the proof.
// Compiling with c++ -O3 -std=c++17 suffices. Redirect stdout to a fresh file.
// All rejection arguments are rechecked by Lean, including every chosen subset.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using I = long long;
constexpr int DEPTH=300, SIZE=80, BAD=100000000;
struct Point { I z, t; };  // height and signed sum on the down-steps
struct Cell { I g; bool live; Point y; };
struct Req { Point y; int first, limit,ix; };
I nodes, leaves, work, tests;
constexpr int q=9, width=14;
constexpr I cutoff=120000;
int deepest;
I uncut=0;int visits=0;int top=0;
constexpr int U=144,DELTA=32;
int F[U][2*DELTA][U];
void prepare(){
 for(int b=0;b<U;b++)for(int z=-DELTA;z<DELTA;z++)for(int k=1;k<=b;k++)
    F[b][z+DELTA][k]=F[b][z+DELTA][k-1]+min(2*(k-z)-1,max(-2*z,2*((b-k)/q)-1));
}
int arrive(Point x,int d,Point y,int bound) {
    I b=bound-d, z=y.z-x.z, t=y.t-x.t+2*z*d;
    if(b<max(0LL,z) || t < -b*b || t > (b-z)*(b-z)-z*z) return BAD;
    if (b>=U || z < -DELTA || z >=DELTA) abort();
    int k=max(0LL,z);k+=int((t-k)&1);
    const int *p=F[b][z+DELTA];
    for(;k<=b;k+=2)if(t<=p[k] && -k*k<=t) return d+k;
    return BAD;
}

bool meet(Req* v,int n) {
    ++work; if(++visits>=4000){++uncut;return true;}
    if(n<=1) return true;
    Req w[SIZE];
    for(int i=0;i<n;++i){
        int c=0;
        auto h=v[i];
        for(int j=0;j<n;++j)if(j!=i){
            auto p=v[j];
            p.first=arrive(h.y,h.first,p.y,p.limit);
            if(p.first==BAD) break;
            w[c++]=p;
        }
        if(c==n-1 && meet(w,c)) return true;
    }
    return false;
}

vector<unsigned char> proof;
I reduced=0, negative=0;
void put(int x){if(x<35||x>126)abort(); proof.push_back(static_cast<unsigned char>(x));}
void writeleaf(vector<Req> &w){
    for(int j=int(w.size())-1;j>=0;--j){
        auto v=w;v.erase(v.begin()+j);
        visits=0;
        if(!meet(v.data(),int(v.size())))w.swap(v);
    }
    I now=work;visits=0;
    if(meet(w.data(),int(w.size())))abort();
    ++negative; reduced+=work-now;
    put(36+int(w.size()));
    for(auto p:w)put(35+p.ix);
}
struct P {Point x; bool up;};
void dfs(const vector<P>& v, I g,int dep){
    top=max(top,int(g));
    if(nodes>=cutoff)return;
    if(dep>=DEPTH){fprintf(stderr,"depth exhausted\n");exit(2);}
    if(dep&&g<=0){put(36);++leaves;return;}
    vector<Req> w;
    int ix=0;
    for(auto p:v) if(p.up){
        auto y=p.x;
        int b=g-1-q*y.z;
        int first=arrive({0,0},0,y,b);
        if(first==BAD){put(37);put(35+ix);++leaves;return;}
        w.push_back({y,first,b,ix++});
    }
    {
        stable_sort(w.begin(),w.end(),[](auto a,auto b) {
            return a.limit-a.first < b.limit-b.first;
        });
        if(int(w.size())>width) w.resize(width);
    }
    ++tests;visits=0;
    if(!meet(w.data(),int(w.size()))){writeleaf(w);++leaves;return;}
    put(35);++nodes;
    deepest=max(deepest,dep);
    for(int e:{1,-1}){
        vector<P> t;
        bool good=true;
        for(auto p:v){
            if(e<0)p.x.t+=2*p.x.z-1;
            p.x.z+=e;
            if(p.x.t||p.x.z)t.push_back(p);
            else if(!p.up)good=false;
        }
        t.push_back({{-1,-1},e>0});
        if(good)dfs(t,g+(e>0?q:-q-1),dep+1);
        else {put(36);++leaves;}
    }
}
int main() {
    prepare();
    dfs({},0,0);
    fprintf(stderr,"q=%d width=%d expanded=%lld rejected=%lld maxExpandedDepth=%d tests=%lld calls=%lld %s\n",
           q,width,nodes,leaves,deepest,tests,work,nodes>=cutoff?"INCOMPLETE":"closed");
    fprintf(stderr,"maximum_credit=%d inconclusive_order_tests=%lld\n",top,uncut);if(nodes>=cutoff || leaves!=nodes+1) return 4;
    if(fwrite(proof.data(),1,proof.size(),stdout)!=proof.size() || fflush(stdout))return 1;
    fprintf(stderr,"joint_leaves=%lld reduced_calls=%lld\n",negative,reduced);
}
