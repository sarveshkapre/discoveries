// Independent finite games. Exact memo keys for up to twenty vertices.
// An unplayed vertex is zero. Actual colors use the integers 1 through k.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Bits=uint32_t;
static int least(Bits b){return __builtin_ctz(b);}
static int size_of(Bits b){return __builtin_popcount(b);}

struct Graph{
    int n;
    Bits adj[20]{};
    explicit Graph(int n0):n(n0){if(n<=0 || n>20)throw runtime_error("size");}
    void add(int u,int v){
        if(u==v || min(u,v)<0 || max(u,v)>=n)throw runtime_error("edge");
        adj[u]|=Bits(1)<<v;
        adj[v]|=Bits(1)<<u;
    }
};
static Graph bridge(int p,int q){
    Graph g(14);
    int edges[][2]={{0,1},{0,3},{0,4},{0,5},{0,6},{1,3},{1,5},{1,6},{2,5},{2,6},{3,4},{3,5},{5,6}};
    for(int a:{0,7})for(auto &e:edges)g.add(a+e[0],a+e[1]);
    g.add(p,7+q);
    return g;
}
static Graph corona(int m,int n){
    Graph g(m*(n+1));
    for(int i=0;i<m;i++){
        if(i)g.add(i-1,i);
        for(int j=0;j<n;j++){
            int v=m+i*n+j;
            g.add(i,v);
            if(j)g.add(v-1,v);
        }
    }
    return g;
}

struct Tree{
    const Graph &g;
    int k;
    bool restricted;
    bool simplify;
    unordered_map<uint64_t,bool> table;
    int c[20]{};
    Tree(const Graph &g0,int k0,bool connected,bool simple):
        g(g0),k(k0),restricted(connected),simplify(simple){
        if(k<1||k>7)throw runtime_error("palette");
    }
    bool visit(Bits remaining, int used) {
        if(!remaining)return true;
        uint64_t key=0;
        int relabel[8]{},seen=0;
        for(int i=0;i<g.n;++i)if(c[i]){
            if(!relabel[c[i]])relabel[c[i]]=++seen;
            key|=uint64_t(relabel[c[i]])<<(3*i);
        }
        auto it=table.find(key);
        if(it!=table.end())return it->second;
        if(used!=seen)throw logic_error("color count");
        const bool alice=(g.n-size_of(remaining))%2==0;
        const Bits full=(2u<<k)-2;
        const Bits named=(2u<<min(k,used+1))-2;
        array<Bits,20> choices{};
        array<pair<int,int>,20> order{};
        int count=0; bool safe=true;
        for(Bits f=remaining;f;f&=f-1){
            int i=least(f);
            Bits colors=full;
            for(Bits t=g.adj[i]&~remaining;t;t&=t-1)colors&=~(1u<<c[least(t)]);
            if(!colors)return false;
            choices[i]=colors;
            const int freedom=size_of(colors), unplayed=size_of(g.adj[i]&remaining);
            if(unplayed>=freedom)safe=false;
            if(restricted && used && !(g.adj[i]&~remaining))continue;
            order[count++]={16*freedom-unplayed,i};
        }
        if(simplify){
            if(safe)return true;
            // Adjacent vertices with the same singleton list cannot both be colored.
            for(Bits t=remaining;t;t&=t-1){
                int u=least(t);
                if(size_of(choices[u])>1)continue;
                for(Bits f=g.adj[u]&remaining;f;f&=f-1)
                    if(choices[u]==choices[least(f)])return false;
            }
        }
        if(!count)throw logic_error("disconnected input");
        if(simplify)sort(order.begin(),order.begin()+count);
        for(int j=0;j<count;++j){
            int i=order[j].second;
            for(Bits f=choices[i]&named;f;f&=f-1){
                int z=least(f);
                c[i]=z;
                bool winner=visit(remaining^(1u<<i),max(used,z));
                c[i]=0;
                if(winner==alice){table.emplace(key,alice);return alice;}
            }
        }
        table.emplace(key,!alice);
        return !alice;
    }
    int solve(){return int(visit((1u<<g.n)-1,0));}
};
int main(int argc,char **argv) {
    if(argc!=2 || (string(argv[1])!="direct" && string(argv[1])!="reduce"))
        throw runtime_error("choose direct or reduce");
    bool fast=string(argv[1])=="reduce";
    for(int p=0;p<7;++p)for(int q=p;q<7;++q){
        Graph g=bridge(p,q);
        cout<<"bridge "<<p<<" "<<q;
        for(bool c:{false,true})for(int k:{4,5})cout<<" "<<Tree(g,k,c,fast).solve();
        cout<<endl;
    }
    for(int m:{2,3})for(int n=2;n<=8 && m*(n+1)<=20;n++){
        Graph g=corona(m,n);
        cout<<"paths "<<m<<" "<<n;
        for(bool c:{false,true})for(int k:{3,4})cout<<" "<<Tree(g,k,c,fast).solve();
        cout<<endl;
    }
}
