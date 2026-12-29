// Standalone check of a five-coefficient row in absolute coordinates.
// Stored numbers are periodically translated by a multiple of 64.
// We compare the queried past, all pending marks and four recent terms.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstring>
#include <climits>
using namespace std;
using I = long long;
using W = unsigned long long;
using U = unsigned;
static_assert(sizeof(W)==8 && sizeof(U)==4 && sizeof(I)==8);
constexpr U D=4096, B=D*128, A=4*B, M=A/64;
struct Window {
    W chosen[M],marked[M];
    U f0,f1,f2,f3;
    bool has(U p)const{return chosen[p/64]>>(p%64)&1ULL;}
    bool ban(U p)const{return marked[p/64]>>(p%64)&1ULL;}
    void pick(U p){chosen[p/64]|=1ULL<<(p%64);}
    void block(U p){marked[p/64]|=1ULL<<(p%64);}
    void shift(){
        // Called with 3B <= f3 < 3B+D. Last three gaps do not exceed D.
        for(W *q:{chosen,marked}){
            memcpy(q,q+M/2,sizeof(W)*(M/2));memset(q+M/2,0,sizeof(W)*(M/2));
        }
        f0-=2*B;f1-=2*B;f2-=2*B;f3-=2*B;
    }
};
static Window live,prevw;
static bool check(U a,U b,U c,U w,U u,I n,I p,U &big,U &back,U &ahead,I &span,I &prefix){
    // Each coefficient is in [-16,16]. Throughout a trial, the four
    // arguments other than y differ from y by at most 3D,2D,D,D.
    // Sum one therefore puts the original dot product within 112D of y.
    // Unsigned arithmetic recovers its exact value, including negatives
    // in the coefficients, because this interval lies inside [0,2^32).
    memset(&live,0,sizeof live);
    live.f0=B;live.f1=B+1;live.f2=B+2;live.f3=B+3;
    for(U i=B;i<B+4;i++)live.pick(i);
    big=1;back=ahead=0;span=4;
    for(I k=4;k<n+p;++k){
        if(live.f3>=3*B)live.shift();
        if(k==n){prevw=live;prefix=span;}
        U y=live.f3, h=a*live.f0+b*live.f1+c*live.f2+w*y;
        U x=y+1,v;
        for(;;){
            // Marked trials are unconditional failures. Skip the initial
            // run of ones in one word. Recheck at word boundaries.
            W free=(~live.marked[x/64])>>(x%64);
            if(!free){x+=64-(x%64);if(x-y>D)return false;continue;}
            x+=__builtin_ctzll(free);
            if(x-y>D)return false;
            v=h+u*x;
            if (v>x) break;
            if (v<x) {
                if (k>=n && v<y) back=max(back,y-v);
                if (!live.has(v)) break;
            }
            ++x;
        }
        if(v>x){ahead=max(ahead,v-x);live.block(v);}
        live.pick(x);big=max(big,x-y);span+=x-y;
        live.f0=live.f1;live.f1=live.f2;live.f2=y;live.f3=x;
    }
    U x=prevw.f3,y=live.f3;
    if(x-prevw.f0!=y-live.f0 || x-prevw.f1!=y-live.f1 || x-prevw.f2!=y-live.f2)return false;
    // back is an upper bound on every queried distance, over the repeated interval.
    for(U d=0;d<=back;d++)if(prevw.has(x-d)!=live.has(y-d))return false;
    for(U d=1;d<=ahead;d++)if(prevw.ban(x+d)!=live.ban(y+d))return false;
    return true;
}
int main(){
    I n,p,total=0,space=0,span,prefix=0;
    int x[5],m,rows=0;U maxd=0,mb=0,mf=0;
    while(scanf("%d",&m)==1){
        if(m!=5)return 2;
        int sum=0;
        for(auto&v:x){
            if(scanf("%d",&v)!=1 || v< -16 || v>16)return 2;
            sum+=v;
        }
        if(sum!=1||!x[0]||!x[4]||scanf("%lld%lld",&n,&p)!=2||n<4||n>(1LL<<43)||p<1||p>(1LL<<43))return 2;
        U d,b,f;
        if(!check(x[0],x[1],x[2],x[3],x[4],n,p,d,b,f,span,prefix)){
            fprintf(stderr,"failed row %d: %d %d %d %d %d %lld %lld\n",rows+1,x[0],x[1],x[2],x[3],x[4],n,p);return 1;
        }
        if(total>LLONG_MAX-(n+p)||space>LLONG_MAX-span||rows>=2000000)return 2;
        ++rows;total+=n+p;space+=span;maxd=max(maxd,d);mb=max(mb,b);mf=max(mf,f);
        printf("%d %d %d %d %d %d %lld %lld %u %u %u %lld %lld\n",m,x[0],x[1],x[2],x[3],x[4],n,p,d,b,f,span,prefix);fflush(stdout);
    }
    if(!feof(stdin)||!rows)return 2;
    fprintf(stderr,"%d rows %lld terms %lld coordinates. max gap %u, back %u, forward %u.\n",rows,total,space,maxd,mb,mf);
}
