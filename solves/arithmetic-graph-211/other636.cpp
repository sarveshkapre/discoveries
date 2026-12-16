// Independent check in C_L x (C_2)^s, with L=636 or 318.
// For each input parameter compare counts, before quotienting out repeated lengths.
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using W=uint64_t;
static void require(bool x) { if(!x) throw logic_error("bad enumeration"); }

constexpr int primes[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67};
constexpr int total=sizeof primes/sizeof primes[0];
struct Label { int factor; int v; };

template<int L,int B> struct Check {
    static_assert(L*B==636);
    using Bits=bitset<L>;
    using State=array<Bits,B>;
    vector<Label> assigned[total];
    int value[212]{};
    W found[total]{};
    int gap[6]{};

    static int sum(int a,int b) {
        return (a/L ^ b/L)*L+(a%L+b%L)%L;
    }
    static int convert(int n) {
        require(0<=n && n<636);
        const int x=n%53, y=n/53;
        for(int i=x;i<636;i+=53) {
            if (B==1 && i%12==y) return i;
            if (B==2 && i%3==y/4 && i%2==y%2 && i/L==(y/2)%2)return i;
        }
        throw logic_error("CRT");
    }
    Check(int d,int e) {
        gap[0]=convert(d);
        gap[1]=gap[0]/L*L+(L-gap[0]%L)%L;
        gap[2]=convert(e);
        gap[3]=gap[2]/L*L+(L-gap[2]%L)%L;
        gap[4]=sum(gap[0],gap[3]);
        gap[5]=sum(gap[1],gap[2]);
        for(int k=0;k<6;k+=2)require(gap[k] && sum(gap[k],gap[k+1])==0);
        for(int a=2;a<=211;++a) {
            int q=a;
            for(int j=0;j<total;++j) {
                int p=primes[j];
                while(q%p==0)q/=p;
                if(q==1){assigned[j].push_back({a/p,a});break;}
            }
        }
    }
    void forbid(State &s,int c)const{
        s[c/L].reset(c%L);
        for(int b:gap){int n=sum(c,b);s[n/L].reset(n%L);}
    }
    void choose(int j,int w,State s) {
        for(auto x:assigned[j]){
            int z=sum(w,value[x.factor]);
            if (!s[z/L].test(z%L))return;
            value[x.v]=z;
            forbid(s,z);
        }
        ++found[j];
        if(j+1==total)throw logic_error("surviving assignment");
        extend(j+1,s);
    }
    void extend(int j,const State &s) {
        const int p=primes[j];
        for (int q=0;q<B;++q) {
            Bits shifts=s[q];
            // Only a necessary condition. Check every candidate label from scratch.
            for (auto x:assigned[j]) {
                if(shifts.none())break;
                if (x.factor==1 || x.factor%p==0)continue;
                int v=value[x.factor], r=v%L;
                const Bits &a=s[q^(v/L)];
                shifts&=(a>>r)|(a<<(L-r));
            }
            for (int start=0;start<L && shifts.any();start+=64, shifts>>=64) {
                W chunk=(shifts&Bits(~W(0))).to_ullong();
                while(chunk){
                    int a=__builtin_ctzll(chunk);chunk&=chunk-1;
                    choose(j,q*L+start+a,s);
                }
            }
        }
    }
    void execute(int k,int d,int e,int t){
        State s;
        for(auto &v:s)v.set();
        forbid(s,0);
        choose(0,convert(t),s);
        cout<<k<<" "<<d<<" "<<e<<" "<<t;
        for(int j=1;j<total;j++)cout<<" "<<found[j];
        cout<<endl;
    }
};

int main(){
    int k,d,e,t;
    while(cin>>k>>d>>e>>t) {
        if(k==0) Check<636,1>(d,e).execute(k,d,e,t);
        else if(k==1) Check<318,2>(d,e).execute(k,d,e,t);
        else throw logic_error("parameter");
    }
    require(cin.eof());
}
