// Maximize the number of uncut edges in a best cut over triangle-free graphs.
// Generate all maximal triangle-free graphs from saturations of vertex deletions.
// Canonical labels and the closed-neighborhood branching below use no graph library.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using U = unsigned;
using Signature = unsigned __int128;
constexpr int N=21;
constexpr int censusLimit=18;
using Graph = std::array<U,N>;
using Census = std::set<Graph>;
U low(U s) { return s & -s; }
int first(U s) { return __builtin_ctz(s); }
int size(U s) { return __builtin_popcount(s); }
U bit(int v) { return 1u<<v; }
U all(int n) { return bit(n)-1; }

// A cell is a bit mask. At a discrete leaf each vertex is a singleton cell.
Graph canon(const Graph& g, int n, Graph cells, int length) {
    while (length<n) {
        Graph next{};
        int num=0;
        for (int i=0;i<length;i++) {
            U block=cells[i];
            if (block==low(block)) { next[num++]=block; continue; }
            std::array<std::pair<Signature,U>,N> parts;
            int k=0;
            for (U todo=block;todo;todo-=low(todo)){
                U neighbors=g[first(todo)];
                Signature sig=0;
                for (int j=0;j<length;j++)
                    sig=(sig<<5)|size(neighbors&cells[j]);
                parts[k++]={sig,low(todo)};
            }
            std::sort(parts.begin(),parts.begin()+k);
            for(int j=0;j<k;j++){
                if (!j || parts[j].first!=parts[j-1].first) ++num;
                next[num-1]|=parts[j].second;
            }
        }
        if (num==length) break;
        cells=next;
        length=num;
    }
    if (length==n) {
        Graph out{},renumber{};
        for(int i=0;i<n;i++) renumber[first(cells[i])]=bit(i);
        for(int i=0;i<n;i++)
            for(U s=g[first(cells[i])];s;s-=low(s))out[i]|=renumber[first(s)];
        return out;
    }
    int at=-1;
    for (int i=0;i<length;i++)
        if(size(cells[i])>1 && (at<0 || size(cells[i])<size(cells[at])))at=i;
    assert(at>=0);
    Graph best{};
    U tried=0;
    for(U s=cells[at];s;s-=low(s)){
        bool twin=false;
        for(U t=tried;t;t-=low(t))
            if(!((g[first(s)]^g[first(t)]) & ~(low(s)|low(t)))) twin=true;
        if(twin)continue;
        Graph child=cells;
        for(int j=length;j>at;j--)child[j]=cells[j-1];
        child[at]=low(s);
        child[at+1]^=low(s);
        Graph value=canon(g,n,child,length+1);
        if (!tried || value<best) best=value;
        tried|=low(s);
    }
    return best;
}
Graph canonical(const Graph& g,int n){return canon(g,n,Graph{all(n)},1);}

bool reaches(const Graph& g,int n,int target);
int minimum_degree(const Graph& g,int n) {
    int delta=n;
    for(int i=0;i<n;i++)delta=std::min(delta,size(g[i]));
    return delta;
}
bool keep(const Graph& child,int m){
    if(m<=censusLimit)return true;
    // At 19 the target is 12, at 20 and 21 it is 16. Each child adds d
    // edges at its new minimum-degree vertex, d <= delta(parent)+1.
    // Two extensions can thus add at most floor(d/2)+floor((d+1)/2)=d.
    int a=minimum_degree(child,m)+1;
    if(m==19)return reaches(child,m,std::min(12,16-a));
    if(m==20)return reaches(child,m,16-a/2);
    assert(m==21);
    return reaches(child,m,16);
}

void extend(const Graph& g,int n,U selected,Census& out){
    Graph h=g;
    for(U s=selected;s;s-=low(s)){
        int v=first(s);
        U neighbors=g[v]&~selected;
        if(size(neighbors)+1<size(selected))return;
        // Every old nonneighbor outside the selection needs a surviving common neighbor.
        U left=all(n)&~(selected|neighbors);
        for(U t=neighbors;t && left;t-=low(t))left&=~g[first(t)];
        if(left)return;
        h[v]=neighbors|bit(n);
    }
    h[n]=selected;
    if(keep(h,n+1))out.insert(canonical(h,n+1));
}

// Every dominating set hits each closed neighborhood. Branch on its first
// available hit in one unhit neighborhood. Include all optional supersets.
void search(const Graph& g,int n,U chosen,U free,U need,int limit,Census& out){
    if(size(chosen)>limit)return;
    if(!need) {
        extend(g,n,chosen,out);
        if(size(chosen)==limit)return;
        for(U s=free;s;s-=low(s))
            search(g,n,chosen|low(s),s-low(s),0,limit,out);
        return;
    }
    if(size(chosen)==limit)return;
    U branch=all(n);
    for(U s=need;s;s-=low(s)){
        U avail=(low(s)|g[first(s)])&free;
        if(size(avail)<size(branch))branch=avail;
    }
    for(U s=branch;s;s-=low(s)){
        free^=low(s);
        search(g,n,chosen|low(s),free,need&~(low(s)|g[first(s)]),limit,out);
    }
}

void augment(const Graph& g,int n,Census& out){
    int delta=minimum_degree(g,n);
    // A vertex of minimum degree in the child has degree at most delta+1.
    // If it has degree delta+1 it neighbors all minimum-degree parent vertices.
    search(g,n,0,all(n),all(n),delta,out);
    U forced=0,need=all(n);
    for(int i=0;i<n;i++)if(size(g[i])==delta){forced|=bit(i);need&=~(bit(i)|g[i]);}
    if(size(forced)<=delta+1){
        // Smaller choices may be repeated, but canonical labels remove duplicates.
        search(g,n,forced,all(n)^forced,need,delta+1,out);
    }
}

// Can this coloring be completed with at most room additional defects?
bool feasible(const Graph& g,U left,U a,U b,int room){
    if(!left)return true;
    int lower=0, priority=-1, chosen=-1, ca=0, cb=0;
    U known=a|b;
    for(U s=left;s;s-=low(s)){
        int v=first(s),x=size(a&g[v]),y=size(b&g[v]);
        lower+=std::min(x,y);
        if(lower>room)return false;
        int p=64*size(g[v]&known)+size(g[v]);
        if(p>priority){priority=p;chosen=v;ca=x;cb=y;}
    }
    if(ca>cb){std::swap(a,b);std::swap(ca,cb);}
    U v=bit(chosen);
    if(feasible(g,left^v,a|v,b,room-ca))return true;
    if(lower-ca+cb>room)return false;
    return feasible(g,left^v,a,b|v,room-cb);
}

bool reaches(const Graph& g,int n,int target) {
    if(target<=0)return true;
    int edges=0;
    for(int i=0;i<n;i++)edges+=size(g[i]);
    edges/=2;
    // A neighborhood is independent, so all edges incident to it are cut.
    U favorite=0;
    int upper=edges;
    for(int i=0;i<n;i++){
        int here=edges;
        for(U s=g[i];s;s-=low(s))here-=size(g[first(s)]);
        if(here<target)return false;
        if(here<upper){favorite=g[i];upper=here;}
    }
    for(;;){
        int change=0,flip=-1;
        for(int i=0;i<n;i++){
            int same=size(g[i]&((favorite&bit(i))?favorite:~favorite));
            int gain=2*same-size(g[i]);
            if(gain>change){change=gain;flip=i;}
        }
        if(!change)break;
        favorite^=bit(flip);
        upper-=change;
        if(upper<target)return false;
    }
    return !feasible(g,all(n)^1u,1u,0,target-1);
}

int cost(const Graph& g,int n,U side){
    int sum=0;
    for(int i=0;i<n;i++)sum+=size(g[i]&((bit(i)&side)?side:~side));
    return sum/2;
}

int value(const Graph& g,int n,int target){
    // Recheck the surviving candidates by Gray order, at the maximum search step.
    U side=0;
    int now=cost(g,n,side),best=now;
    for(U step=1;step<bit(n-1);step++){
        int v=first(step), degree=size(g[v]), ones=size(g[v]&side);
        int opposite=(side&bit(v))?degree-ones:ones;
        now+=2*opposite-degree;
        if(now<target)return -1;
        best=std::min(best,now);
        side^=bit(v);
    }
    return best;
}

Census all_extremal(int n,int beta,const Census& top){
    Census found=top;
    std::vector<Graph> queue(top.begin(),top.end());
    while(!queue.empty()){
        Graph g=queue.back();
        queue.pop_back();
        for(int i=0;i<n;i++)for(U s=g[i]&all(i);s;s-=low(s)){
            Graph h=g;
            h[i]^=low(s);
            h[first(s)]^=bit(i);
            if(!reaches(h,n,beta))continue;
            if(found.insert(canonical(h,n)).second)queue.push_back(h);
        }
    }
    return found;
}

int main(){
    static_assert(5*N<128 && N<32);
    Census layer{Graph{}};
    for(int n=1;n<=N;n++){
        int best=(n>=20?16:(n==19?12:0));
        Census top;
        for(const auto& g:layer){
            if(!reaches(g,n,best))continue;
            int b=value(g,n,best);
            if(b<best)continue;
            if(b>best){best=b;top.clear();}
            top.insert(g);
        }
        assert(!top.empty());
        auto ext=all_extremal(n,best,top);
        // Columns: order, retained maximal classes, optimum, maximal ties, all ties.
        std::cout<<n<<' '<<layer.size()<<' '<<best<<' '<<top.size()<<' '<<ext.size()<<std::endl;
        for(const auto& g:ext){
            std::cerr<<n<<' '<<best<<' '<<top.count(g);
            for(int j=0;j<n;j++)std::cerr<<' '<<g[j];
            std::cerr<<'\n';
        }
        if(n==18)assert(best>=12);
        if(n==19)assert(best>=12);
        if(n>=20)assert(best>=16);
        if(n==N)break;
        Census next;
        for(const auto& g:layer) {
            if(n==19 && !reaches(g,n,16-(minimum_degree(g,n)+1))) continue;
            augment(g,n,next);
        }
        layer.swap(next);
    }
}
