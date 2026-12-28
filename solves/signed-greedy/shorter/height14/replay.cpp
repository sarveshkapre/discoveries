// Independently replay a period certificate using the original linear
// forms. Every coordinate lookup is exact and bounded. Only the tested
// interval's actual backward look is compared at the two boundaries.
#include<cstdint>
#include<cstdlib>
#include<cstdio>
#include<algorithm>
using namespace std;
using N=long long;
static_assert(sizeof(N)>=8);
constexpr int W=32768;
struct State{
 N A[W], F[W], last[4];
 bool chosen(N z)const{return z>=0 && A[z%W]==z;}
 bool blocked(N z)const{return z>=0 && F[z%W]==z;}
};
static bool replay(int m,N c[],N n,N p){
 if(m<3||m>5||n<m-1||p<1||n>100000000000LL||p>100000000000LL)return false;
 N sum=0;for(int i=0;i<m;i++){if(c[i]<-100||c[i]>100)return false;sum+=c[i];}
 if(sum!=1||!c[0]||!c[m-1])return false;
 State st={}, old={};
 fill(st.A,st.A+W,-1);fill(st.F,st.F+W,-1);
 for(int i=0;i<m-1;i++)st.A[i]=st.last[i]=i;
 N reach=0,look=0;
 for(N count=m-1;count<n+p;count++){
  if(count==n)old=st;
  N u=0;
  for(int i=0;i<m-1;i++)u+=c[i]*st.last[i];
  N y=st.last[m-2],x=y+1,v;
  while(true){
   v=u+c[m-1]*x;
   if(y-v>=W||x-y>=W||v-x>=W)return false;
   if(count>=n)look=max(look,y-v);
   if(!st.blocked(x)&&v!=x&&!st.chosen(v))break;
   x++;
  }
  if(v>x){st.F[v%W]=v;reach=max(reach,v-x);}
  st.A[x%W]=x;
  for(int i=0;i<m-2;i++)st.last[i]=st.last[i+1];
  st.last[m-2]=x;
 }
 N x=old.last[m-2],y=st.last[m-2];
 for(int i=0;i<m-1;i++)if(x-old.last[i]!=y-st.last[i])return false;
 for(N i=0;i<=look;i++)if(old.chosen(x-i)!=st.chosen(y-i))return false;
 for(N i=1;i<=reach;i++)if(old.blocked(x+i)!=st.blocked(y+i))return false;
 return true;
}
int main(){
 int m;N c[5],n,p,lines=0,steps=0;
 while(scanf("%d",&m)==1){
  if(m<3||m>5)return 2;
  for(int i=0;i<m;i++)if(scanf("%lld",&c[i])!=1)return 2;
  if(scanf("%lld%lld",&n,&p)!=2)return 2;
  if(!replay(m,c,n,p)){fprintf(stderr,"replay failed at row %lld\n",lines+1);return 1;}
  lines++;steps+=n+p;
 }
 if(!feof(stdin)||!lines)return 2;
 printf("verified %lld periods, %lld total terms including seeds\n",lines,steps);
}
