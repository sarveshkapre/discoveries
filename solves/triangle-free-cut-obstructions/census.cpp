// Generate connected graphs by adding one vertex. Canonical keys use individualization
// and equitable refinement. A key encodes the full adjacency matrix of one labeling.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <string>
#include <vector>

using Mask = unsigned;
using Graph = std::array<Mask, 12>;
using Cells = std::vector<Mask>;
using Key = unsigned __int128;

int count(Mask s) { return __builtin_popcount(s); }
int first(Mask s) { return __builtin_ctz(s); }
Mask low(Mask s) { return s & -s; }

Cells refine(const Graph& g, Cells cells) {
    while (true) {
        Cells next;
        for (Mask cell : cells) {
            std::map<Key,Mask> buckets;
            for (Mask todo=cell; todo; todo-=low(todo)) {
                Mask v=low(todo);
                Key signature=0;
                for (Mask block : cells)
                    signature=(signature<<4) | count(g[first(v)] & block);
                buckets[signature] |= v;
            }
            for (auto entry : buckets) next.push_back(entry.second);
        }
        if (next.size()==cells.size()) return next;
        cells=next;
    }
}

Key canonical(const Graph& g, const Cells& initial) {
    Cells cells=refine(g,initial);
    auto chosen=cells.end();
    for (auto it=cells.begin(); it!=cells.end(); ++it)
        if (count(*it)>1 && (chosen==cells.end() || count(*it)<count(*chosen))) chosen=it;
    if (chosen==cells.end()) {
        Key result=0;
        for (std::size_t i=0; i<cells.size(); ++i)
            for (std::size_t j=0; j<i; ++j)
                result=(result<<1) | bool(g[first(cells[i])] & cells[j]);
        return result;
    }
    Key best=~Key(0);
    Mask tried=0;
    for (Mask todo=*chosen; todo; todo-=low(todo)) {
        Mask v=low(todo);
        bool twin=false;
        for (Mask prev=tried; prev; prev-=low(prev)) {
            Mask w=low(prev);
            if (((g[first(v)] ^ g[first(w)]) & ~(v|w))==0) twin=true;
        }
        if (twin) continue; // Swapping v and w fixes every other vertex and all cells.
        tried |= v;
        Cells child=cells;
        auto pos=child.begin()+(chosen-cells.begin());
        *pos ^= v;
        child.insert(pos,v);
        best=std::min(best,canonical(g,child));
    }
    return best;
}

bool independent(const Graph& g, Mask s) {
    for (Mask t=s; t; t-=low(t)) if (g[first(t)] & s) return false;
    return true;
}

int beta(const Graph& g, int n) {
    int degree_sum=0;
    for (int i=0; i<n; ++i) degree_sum+=count(g[i]);
    int cost=degree_sum/2, best=cost;
    Mask side=0;
    for (Mask step=1; step<(1u<<(n-1)); ++step) {
        Mask v=low(step), neighbors=g[first(v)];
        int ones=count(side & neighbors), degree=count(neighbors);
        int opposite=(side & v) ? degree-ones : ones;
        cost+=2*opposite-degree;
        side^=v;
        best=std::min(best,cost);
    }
    return best;
}

bool colorable(const Graph& g, Mask available, Mask classes[12], int used, int bound) {
    if (!available) return true;
    int selected=-1, score=-1;
    for (Mask t=available;t;t-=low(t)){
        int v=first(t), blocked=0;
        for (int j=0;j<used;j++) if (g[v]&classes[j]) blocked++;
        if (blocked==bound) return false;
        int priority=16*blocked+count(g[v]&available);
        if (priority>score){score=priority;selected=v;}
    }
    Mask node=1u<<selected;
    for(int j=0;j<=used && j<bound;j++) if(!(g[selected]&classes[j])){
        classes[j]|=node;
        bool yes=colorable(g,available^node,classes,std::max(used,j+1),bound);
        classes[j]^=node;
        if(yes)return true;
    }
    return false;
}

int chromatic(const Graph& g, int n) {
    if (n>10){
        Mask classes[12]={};
        for(int colors=2; colors<n; colors++)
            if (colorable(g,(1u<<n)-1,classes,0,colors))return colors;
        return n;
    }
    // Construct a coloring from independent sets meeting the least remaining vertex.
    const Mask full=(1u<<n)-1;
    std::vector<int> dp(full+1,n+1);
    dp[0]=0;
    for (Mask s=1; s<=full; ++s) {
        Mask v=low(s), allowed=s & ~v & ~g[first(v)];
        for (Mask sub=allowed; ; sub=(sub-1) & allowed) {
            if (independent(g,sub)) dp[s]=std::min(dp[s],1+dp[s^(sub|v)]);
            if (!sub) break;
        }
    }
    return dp[full];
}

void census(bool triangle_free, int limit) {
    std::map<Key,Graph> layer{{0,Graph{}}};
    for (int n=1; n<=limit; ++n) {
        std::map<std::pair<int,int>,unsigned> histogram;
        std::map<Key,Graph> next;
        for (const auto& item : layer) {
            const Graph& g=item.second;
            int colors=chromatic(g,n), missed=beta(g,n);
            ++histogram[{colors,missed}];
            if (triangle_free && ((n==12 && missed>=5) || (n==11 && colors==4) || (n==10 && missed>=4))) {
                std::cerr<<n<<" "<<colors<<" "<<missed;
                for(int i=0;i<n;i++)std::cerr<<" "<<g[i];
                std::cerr<<'\n';
            }
            if (n==limit) continue;
            for (Mask s=1; s<(1u<<n); ++s) {
                if (triangle_free && !independent(g,s)) continue;
                Graph child=g;
                child[n]=s;
                for (Mask t=s; t; t-=low(t)) child[first(t)] |= 1u<<n;
                next.try_emplace(canonical(child,{(1u<<(n+1))-1}),child);
            }
        }
        for (auto entry : histogram)
            std::cout<<(triangle_free ? "triangle-free" : "all")<<"\t"<<n<<"\t"
                     <<entry.first.first<<"\t"<<entry.first.second<<"\t"<<entry.second<<"\n";
        std::cout.flush();
        layer.swap(next);
    }
}

int main() {
    static_assert(12*11/2 < 128);
    census(false,7);
    census(true,12);
}
