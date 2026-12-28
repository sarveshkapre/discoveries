// A second replay using prefix sums and a sliding window of marked and chosen
// coordinates. Feed the tables already checked for coverage by coverage.py.
// Input for one row: length m, the m coefficients, prefix length n, period p.
// A candidate at distance d from y marks y + u*d minus the dot product
// of the first m-2 prefix sums and the preceding m-2 gaps in forward order.
#ifdef NDEBUG
#error "Build with assertions enabled."
#endif
#include <cstdlib>
#include <cstdio>
#include <cstring>
#include <algorithm>
#include <cassert>
using namespace std;
constexpr int B=32768, M=1<<18;
unsigned char state[M], saved[2*B+1];
long long tests=0, terms=0;
int high=0, low=0, big=0;
template<int h> bool verify(int *c,long long n,long long p) {
  int partial[h],g[h],remember[h] = {};
  int u=c[h];
  assert(c[0]!=0 && u!=0);
  partial[0]=c[0];for(int i=1;i<h;++i) partial[i]=partial[i-1]+c[i];
  assert(partial[h-1]+u==1 && n>=h && p>0);
  for(int i=0;i<h;++i)g[i]=1;
  memset(state,0,M);
  int y=B+h;
  for(int i=1;i<=h;i++)state[B+i]=1;
  int maxback=0;
  for(long long k=h;k<n+p;k++) {
    if(y+2*B>=M) {
      memmove(state,state+y-B,2*B+1);
      memset(state+2*B+1,0,M-(2*B+1));
      y=B;
    }
    if(k==n) {
      memcpy(saved,state+y-B,2*B+1);
      memcpy(remember,g,sizeof g);
    }
    int bias=0;
    for(int j=0;j<h-1;j++)bias-=partial[j]*g[j];
    for(int d=1;;d++){
      int offset=bias+u*d;
      tests++;
      assert(d<B && offset>=-B && offset<=2*B && offset-d<=B);
      low=max(low,-offset);high=max(high,offset-d);
      if(k>=n)maxback=max(maxback,-offset);
      if(offset==d || state[y+d]==2 || state[y+offset]==1)continue;
      if(offset>d)state[y+offset]=2;
      state[y+d]=1; y+=d;
      big=max(big,d);
      for(int j=1;j<h-1;++j)g[j-1]=g[j];
      g[h-2]=d;
      break;
    }
  }
  for(int j=0;j<h-1;++j)if(g[j]!=remember[j]){printf("gaps %d %d\n",g[j],remember[j]);return false;}
  for(int i=-maxback;i<=0;i++)if((state[y+i]==1)!=(saved[B+i]==1)){printf("past %d\n",i);return false;}
  for(int i=1;i<=B;i++)if((state[y+i]==2)!=(saved[B+i]==2)){printf("future %d\n",i);return false;}
  terms+=n+p;
  return true;
}
int main(){
  int m,c[5],rows=0; long long n,p;
  while(scanf("%d",&m)==1) {
    assert(3<=m&&m<=5);
    for(int j=0;j<m;j++){assert(scanf("%d",c+j)==1);assert(c[j]>=-100&&c[j]<=100);}
    assert(scanf("%lld%lld",&n,&p)==2);
    assert(0<n&&n<=100000000000LL&&p>0&&p<=100000000000LL);
    bool ok=m==3?verify<2>(c,n,p):m==4?verify<3>(c,n,p):verify<4>(c,n,p);
    if(!ok) { printf("mismatch row %d\n",rows+1);return 2;}
    ++rows;
  }
  if (!feof(stdin)) return 1;
  printf("checked %d witnesses, %lld terms, %lld trials, max(back, forward, gap)=(%d,%d,%d)\n",rows,terms,tests,low,high,big);
  return rows?0:1;
}
