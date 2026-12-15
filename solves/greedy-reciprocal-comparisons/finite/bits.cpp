#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
#include <cmath>

using namespace std;
using I=long long;
using U=uint64_t;
using Seq=vector<I>;
using V=vector<U>;
struct Layer {
    I W;
    vector<vector<I>> center;
    vector<vector<V>> bits;
    Layer(int h,I w,bool full):W(w),center(h+1,Seq(h+1)) {
        if(full)bits.resize(h+1,vector<V>(h+1));
    }
};

static void merge(V &a, const V &b, I shift){
    I w=shift>>6;
    int s=shift&63, i=0;
    if(!s){for(U x:b)a[w+i++]|=x;return;}
    U last=0;
    for(U x:b){
        a[w+i++]|=(x<<s)|last;
        last=x>>(64-s);
    }
    if(last)a[w+i]|=last;
}
static U readbits(const V &b,I pos){
    if(pos<0)return pos<=-64?0:b[0]<<(-pos);
    I i=pos>>6;
    int s=pos&63;
    if(i>=(I)b.size())return 0;
    if(s==0)return b[i];
    U u=b[i]>>s;
    if(i+1<(I)b.size())u|=b[i+1]<<(64-s);
    return u;
}
static constexpr I inf=1LL<<60;
class Solver {
    int h, full_d;
    vector<Layer> ds;
    static I floorq(I x,I y){return x/y-int(x%y<0);}
    static I ceilq(I x,I y){return -floorq(-x,y);}
public:
    Solver(int h,int d):h(h),full_d(d){
        ds.emplace_back(h,0,true);
        for(int p=0;p<=h;p++)for(int q=0;q<=h;q++)ds[0].bits[p][q]={1};
    }
    void add(I w){
        int d=ds.size();
        bool full=d<=full_d && w<=800000000/(h+1)/(h+1)/h;
        ds.emplace_back(h,w,full);
        auto &a=ds[d-1],&b=ds[d];
        assert(0<w && w>a.W);
        for(int p=0;p<=h;p++)for(int q=0;q<=h;q++) {
            if(full){
                V &v=b.bits[p][q];
                v.resize(((p+q)*w>>6)+1);
                merge(v,a.bits[p][q],q*(w-a.W));
                if(p)merge(v,b.bits[p-1][q],w);
                if(q)merge(v,b.bits[p][q-1],0);
                I i=q*w>>6;
                U u=((U(1)<<(q*w&63))-1);
                while((v[i]|u)==~U(0)){
                    i++;u=0;
                    if(i==(I)v.size())break;
                }
                b.center[p][q]=64*i+(i==(I)v.size()?0:std::countr_one(v[i]|u))-q*w-1;
            } else {
                I l=a.center[p][q];
                for(int j=1;j<=p;j++){
                    if(j*w-a.center[q][p-j]>l+1)break;
                    l=max(l,j*w+a.center[p-j][q]);
                }
                b.center[p][q]=l;
            }
        }
    }
    void pop(){ds.pop_back();}
    U hit(I x,int p,int q,int d,U need=~U(0))const{
        auto &b=ds[d];
        I w=b.W;
        if(x>p*w || x+63< -q*w)return 0;
        if(x+63<=b.center[p][q] && x>=-b.center[q][p])return ~U(0);
        if(!b.bits.empty())return readbits(b.bits[p][q],x+q*w);
        auto &a=ds[d-1];
        I z=a.W,l=x-p*z,r=x+63+q*z;
        int lo=max<I>(-q,ceilq(l,w-(l>0?z:0)));
        int hi=min<I>(p,floorq(r,w-(r<0?z:0)));
        if(lo>hi)return 0;
        int near=clamp<int>((x+31+(x>=-31?w/2:-w/2))/w,lo,hi);
        U done=0;
        for(int i=0;i<=2*(hi-lo);i++) {
            int j=near+(i%2?(i+1)/2:-i/2);
            if(j<lo||j>hi)continue;
            I y=x-j*w;
            int P=p-max(j,0),Q=q+min(j,0);
            if(y+63<=a.center[P][Q] && y>=-a.center[Q][P])return ~U(0);
            done|=hit(y,P,Q,d-1,need&~done);
            if((done&need)==need)return done;
        }
        return done;
    }
    static constexpr int blk=64;
    using Block=array<U,blk>;
    bool occupy(I x,int p,int q,int d,Block &out,int beg,int end)const{
        auto &b=ds[d];
        while(beg<end&&out[beg]==~U(0))beg++;
        while(beg<end&&out[end-1]==~U(0))end--;
        if(beg==end)return true;
        I w=b.W;
        if(x+64*beg>p*w || x+64*end-1< -q*w)return false;
        if(x+64*end-1<=b.center[p][q] && x+64*beg>=-b.center[q][p]){
            fill(out.begin()+beg,out.begin()+end,~U(0));
            return true;
        }
        if(!b.bits.empty()){
            const auto &a=b.bits[p][q];
            I start=x+q*w+64*beg;
            U all=~U(0);
            I i=start>>6; int s=start&63;
            if(start>=0 && i+end-beg<(I)a.size() && s){
                for(int j=beg;j<end;j++,i++)
                    all&=(out[j]|=(a[i]>>s)|(a[i+1]<<(64-s)));
            } else {
                for(int j=beg;j<end;j++)
                    all&=(out[j]|=readbits(a,x+q*w+64*j));
            }
            return all==~U(0);
        }
        auto &a=ds[d-1];
        I z=a.W,l=x+64*beg-p*z,r=x+64*end-1+q*z;
        int lo=max<I>(-q,ceilq(l,w-(l>0?z:0)));
        int hi=min<I>(p,floorq(r,w-(r<0?z:0)));
        if(lo>hi)return false;
        I mid=x+32*(beg+end);
        int near=clamp<int>((mid+(mid>=0?w/2:-w/2))/w,lo,hi);
        for(int i=0;i<=2*max(hi-near,near-lo);i++){
            int j=near+(i%2?(i+1)/2:-i/2);
            if(j<lo||j>hi)continue;
            I y=x-j*w;
            int P=p-max(j,0),Q=q+min(j,0);
            if(occupy(y,P,Q,d-1,out,beg,end))return true;
        }
        return false;
    }
    I next(I lo=0,I hi=inf)const{
        auto &b=ds.back();
        I x=max({lo,b.W+1,b.center[h][h-1]+1});
        I upper=min(hi,h*b.W+1);
        Block marks;
        while(x<=upper){
            marks.fill(0);
            if(!occupy(x,h,h-1,ds.size()-1,marks,0,blk)){
                for(int i=0;i<blk;i++){
                    U missing=~marks[i];
                    while(missing){
                        I y=x+64*i+std::countr_zero(missing);
                        if(y>upper)return max(lo,h*b.W+1);
                        bool ok=true;
                        for(int s=2;s*y<=h*b.W;s++)
                            if(hit(s*y,h,h-s,ds.size()-1,1)&1){ok=false;break;}
                        if(ok)return y;
                        missing&=missing-1;
                    }
                }
            }
            x+=64*blk;
        }
        return max(lo,h*b.W+1);
    }
    I center(int p,int q)const{return ds.back().center[p][q];}
    I firstmiss(int p,int q)const{
        I x=center(p,q)+1;
        Block marks;
        for(;;x+=64*blk){
            marks.fill(0);
            if(occupy(x,p,q,ds.size()-1,marks,0,blk))continue;
            for(int i=0;i<blk;i++)if(~marks[i])return x+64*i+std::countr_zero(~marks[i]);
        }
    }
};
