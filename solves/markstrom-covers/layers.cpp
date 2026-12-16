// C4, C8, C16-free graphs of degeneracy at most two.
// Canonical labels and the successive vertex extensions below use no graph library.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <utility>
using U = unsigned;
using Signature = unsigned __int128;
constexpr int N=24;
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

// Test for a simple path of d edges to w without visiting w early.
bool path(const Graph& g,int v,int w,int d,U blocked){
 if(d==1)return g[v]&bit(w);
 for(U s=g[v]&~(blocked|bit(w));s;s-=low(s)){
  if(path(g,first(s),w,d-1,blocked|low(s)))return true;
 }
 return false;
}
int main(int argc,char** argv){
 int cap=argc>1?std::stoi(argv[1]):9;
 if(cap<3 || cap>10) return 2;
 Census layer{Graph{}};
 for(int n=1;n<=N;n++){
  Census next;
  int min_loss=2*n;
  for(const auto& g:layer){
   int loss=2*n;
   for(int i=0;i<n;i++)loss-=size(g[i]&all(i));
   min_loss=std::min(min_loss,loss);
   if(n==N)continue;
   // The pair (-1,-1) adds an isolate. A single -1 means one neighbor.
   for(int a=-1;a<n;a++)for(int b=-1;b<std::max(a,0);b++){
    int cost=loss+(a<0)+(b<0);if(cost>cap)continue;
    if(b>=0){
      if(g[a]&g[b])continue;
      if(n>=7 && path(g,a,b,6,bit(a)))continue;
      if(n>=15 && path(g,a,b,14,bit(a)))continue;
    }
    Graph h=g;
    if(a>=0){h[n]|=bit(a);h[a]|=bit(n);}
    if(b>=0){h[n]|=bit(b);h[b]|=bit(n);}
    next.insert(canonical(h,n+1));
   }
  }
  std::cout<<n<<" "<<min_loss<<" "<<layer.size()<<std::endl;
  if(n==N) return 1;
  if(next.empty()) {
    std::cout<<"First empty layer "<<n+1<<" at deficit at most "<<cap<<std::endl;
    return 0;
  }
  layer.swap(next);
 }
}
