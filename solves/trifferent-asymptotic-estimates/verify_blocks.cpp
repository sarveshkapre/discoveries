#include <algorithm>
#include <array>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <vector>
using namespace std; using U=uint64_t;
int k,N,H,W,limit; vector<vector<int>> v; vector<array<U,9>> hits; vector<int> extras; long long best[41],seen[41];
int dot(int a,int b){int s=0;for(int j=0;j<k;j++)s+=v[a][j]*v[b][j];return s%3;}
int pow3(int e){int n=1;while(e--)n*=3;return n;}
void rec(int start,int n,array<U,9> covered){int count=0;for(int j=0;j<W;j++)count+=__builtin_popcountll(covered[j]);long long bad=3*pow3(k)-2+12ll*(H-count);best[n]=min(best[n],bad);seen[n]++;if(n==limit)return;for(int j=start;j<(int)extras.size();j++){auto next=covered;for(int i=0;i<W;i++)next[i]|=hits[extras[j]][i];rec(j+1,n+1,next);}}
int main(){for(k=1;k<=4;k++){
 v.clear();extras.clear();for(int t=1;t<pow3(k);t++){vector<int>x(k);int u=t;for(auto&z:x){z=u%3;u/=3;}int first=0;while(!x[first])first++;if(x[first]==1)v.push_back(x);}N=v.size();hits.assign(N,{});H=0;
 // direct covering of H_c \ H_a, with a[pivot(c)]=0 as unique projective quotient representative
 for(int c=0;c<N;c++){int pivot=0;while(!v[c][pivot])pivot++;for(int a=0;a<N;a++)if(v[a][pivot]==0){for(int g=0;g<N;g++)if(dot(c,g)==0&&dot(a,g)!=0)hits[g][H/64]|=1ull<<(H%64);H++;}}
 W=(H+63)/64;array<U,9> base{};for(int g=0;g<N;g++){if(count(v[g].begin(),v[g].end(),0)==k-1){for(int j=0;j<W;j++)base[j]|=hits[g][j];}else extras.push_back(g);}
 fill(best,best+41,LLONG_MAX);fill(seen,seen+41,0);limit=(k==4?11:N);rec(0,k,base);for(int n=k;n<=limit;n++)cout<<k<<' '<<n<<' '<<best[n]<<' '<<seen[n]<<'\n';
 }}
