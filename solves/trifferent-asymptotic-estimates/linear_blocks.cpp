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
using namespace std;using U=uint64_t;
int k,nq;vector<array<int,4>> pts;vector<U> H;U line[40][40];int power[5]={1,3,9,27,81};
int dot(array<int,4>a,array<int,4>b){int s=0;for(int i=0;i<k;i++)s+=a[i]*b[i];return s%3;}
int code(array<int,4>a){for(int i=0;i<k;i++)if(a[i]){int r=0;for(int j=0;j<k;j++)r+=((a[i]==2?2:1)*a[j]%3)*power[j];return r;}return 0;}
long long bcnt(U mask){long long s=1;for(U h:H){U a=mask&h;int m=__builtin_popcountll(a),rank;if(m<=1)rank=m;else if(k==3)rank=2;else if(m>=5)rank=3;else{int i=__builtin_ctzll(a);int j=__builtin_ctzll(a&(a-1));rank=(a&~line[i][j])?3:2;}s+=2*power[k-rank];}return s;}
long long best[41];U bm[41];long long examined[41];int maxn;void go(int i,int n,U mask){long long b=bcnt(mask);examined[n]++;if(b<best[n]){best[n]=b;bm[n]=mask;}if(n==maxn)return;for(int j=i;j<nq;j++)if(!(mask&(1ull<<j)))go(j+1,n+1,mask|(1ull<<j));}
int main(int argc,char**argv){if(argc!=3) return 2; k=atoi(argv[1]);maxn=atoi(argv[2]);if(!((k==3 && maxn==13)||(k==4 && maxn==11)))return 2;map<int,int> idx;for(int a=1;a<power[k];a++){array<int,4>v{};for(int j=0;j<k;j++)v[j]=a/power[j]%3;if(code(v)==a){idx[a]=pts.size();pts.push_back(v);}}
nq=pts.size();for(auto c:pts){U m=0;for(int j=0;j<nq;j++)if(dot(c,pts[j])==0)m|=1ull<<j;H.push_back(m);}for(int i=0;i<nq;i++)for(int j=0;j<nq;j++)for(int a=0;a<3;a++)for(int b=0;b<3;b++){array<int,4> v{};for(int t=0;t<k;t++)v[t]=(a*pts[i][t]+b*pts[j][t])%3;int c=code(v);if(c)line[i][j]|=1ull<<idx[c];}
U base=0;for(int j=0;j<k;j++)base|=1ull<<idx[power[j]];fill(best,best+41,LLONG_MAX);go(0,k,base);for(int n=k;n<=maxn;n++){double g=pow((double)power[k]*power[k]/best[n],1.0/(2*n));cout<<k<<" "<<n<<" "<<best[n]<<" "<<setprecision(12)<<g<<" examined "<<examined[n]<<" pts ";for(int j=0;j<nq;j++)if(bm[n]>>j&1){for(int t=0;t<k;t++)cout<<pts[j][t];cout<<",";}cout<<endl;}}
