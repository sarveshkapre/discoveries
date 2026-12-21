// Integer envelopes for the eighth term. Compile with assertions enabled.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <bit>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <array>
#include <vector>
#include <numeric>
#include <cstdint>
#include <cstdlib>
#include <utility>
using namespace std;
using P=array<int,5>;
P b[5];
int n,volume,dim[5];
int mod(int x,int m){int r=x%m;return r<0?r+m:r;}
int id(P a){
  int k=0;
  for(int i=4;i>=0;--i){
    int s=mod(a[i],dim[i]);
    k=k*dim[i]+s;
    int q=(a[i]-s)/dim[i];
    for(int j=0;j<i;j++)a[j]-=q*b[i][j];
  }
  return k;
}
P at(int k){
  P a{};
  for(int i=0;i<5;++i){a[i]=k%dim[i];k/=dim[i];}
  return a;
}
P comb(P p,int q,P a){for(int j=0;j<5;++j)p[j]+=q*a[j];return p;}
void print(P a){for(auto q:a)cout<<q<<' ';}
void setup(){
    // Read the five triangular rows from the verifier.
    volume=1;
    for(int j=0;j<5;j++){
        for(int i=0;i<=j;i++){
            cin>>b[j][i];
            assert(cin && b[j][i]>=0 && b[j][i]<=48);
        }
        dim[j]=b[j][j];
        assert(dim[j]>0);
        volume*=dim[j];
    }
    n=dim[0];
    assert((n==12 && volume==5184)||(n==48 && volume==5806080));
    for(int i=0;i<volume;i++)assert(id(at(i))==i);
}
// env[v] = max_e(f[v+e]-sum e), e nonnegative.
vector<int> envelope(vector<int> g){
  vector<vector<int>> buckets(n+1);
  for(int i=0;i<volume;i++)buckets[g[i]].push_back(i);
  for(int h=n;h>1;--h){
    for(int i:buckets[h]){
      if(g[i]!=h)continue;
      P z=at(i);
      for(int d=0;d<5;d++){
        --z[d];int p=id(z);++z[d];
        if(g[p]<h-1){g[p]=h-1;buckets[h-1].push_back(p);}
      }
    }
  }
  return g;
}

struct Point{int idx,len;};
int main(){
 setup();
 int threshold=n==12?3:11;
 // Group lattice lengths by their integral representatives.
 vector<Point> pts;
 for(int a=0;a<n;a++)for(int u=0;u<n-a;u++)for(int z=0;z<n-a-u;z++)
 for(int y=0;y<n-a-u-z;y++)for(int x=0;x<n-a-u-z-y;x++)
    pts.push_back({id({x,y,z,u,a}),n-a-u-z-y-x});
 sort(pts.begin(),pts.end(),[](Point p,Point q){return p.idx<q.idx||(p.idx==q.idx&&p.len>q.len);});
 vector<int> full(volume);
 vector<vector<Point>> sums;
 for(int i=0;i<(int)pts.size();){
  int p=i,q=0;
  while(i<(int)pts.size()&&pts[p].idx==pts[i].idx){
    q+=pts[i].len;int a=i-p;
    if(a>=(int)sums.size())sums.emplace_back();
    sums[a].push_back({pts[p].idx,q});i++;
  }
  assert(q<=n);
  full[pts[p].idx]=q;
 }
 // The all-ones corner gives an inexpensive first rejection.
 vector<int> cells;
 auto G=envelope(std::move(full));
 for(int p=0;p<volume;p++)if(G[p]<=threshold+5)cells.push_back(id(comb(at(p),-1,{1,1,1,1,1})));
 cout<<volume<<" "<<cells.size()<<" "<<sums.size()<<endl;
 // Precompute 32 offsets.
 vector<array<int,32>> variants;
 for(int p:cells){
    P c=at(p);
    array<int,32> ar{};
    for(int mask=0;mask<32;mask++){
      P y=c;
      for(int k=0;k<5;k++)y[k]+=(mask>>k)&1;
      ar[mask]=id(y);
    }
    variants.push_back(ar);
 }
 vector<vector<array<int,3>>> cuts(cells.size());
 vector<size_t> live(cells.size());
 iota(live.begin(),live.end(),0);
 for(int a=1;a<=(int)sums.size();a++){
    vector<int> f(volume);
    for(auto p:sums[a-1])f[p.idx]=p.len;
    f=envelope(std::move(f));
    vector<size_t> surv;
    for(auto i:live){
      bool win=true;
      for(int mask=0;mask<32;mask++){
         int h=f[variants[i][mask]],s=popcount((unsigned)mask);
         if(h-s-a*(5-s)>threshold){win=false;break;}
         if(h>threshold)cuts[i].push_back({a,mask,h-s});
      }
      if(win)surv.push_back(i);
    }
    live=std::move(surv);

 }
 // Each triple is (a, subset mask, intercept).
 for(auto i:live){
   print(at(cells[i]));
   for(auto r:cuts[i])cout<<r[0]<<' '<<r[1]<<' '<<r[2]<<' ';
   cout<<'\n';
 }
}
