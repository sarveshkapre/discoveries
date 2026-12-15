// Second finite check. Divide out primes and group the possible lengths
// by powers of two. Verify LCM comparisons by prime-power incidence.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace alt {
using namespace std;
using Z=long long;
constexpr int step=65536,bound=382,maxp=bound*18;
constexpr Z stop=15000000000LL;

void check(bool ok) {if(!ok) throw logic_error("check failed");}

vector<int> primes() {
    vector<int> out;
    for(int i=2;i<=123000;i++) {
        bool ok=true;
        for(int p:out) {
            if(p*p>i)break;
            if(i%p==0) { ok=false;break; }
        }
        if(ok)out.push_back(i);
    }
    return out;
}
const vector<int> prime=primes();

bool has(Z first,int length,Z q) {
    return (first+length)/q>first/q;
}

bool seen(Z y,Z first,int length) {
    for(Z p:prime) {
        if(p*p>y)break;
        if(y%p)continue;
        Z q=1;
        do { y/=p;q*=p; } while(y%p==0);
        if(!has(first,length,q))return false;
    }
    return y==1 || has(first,length,y);
}

void unequal(Z n,Z m,int k) {
    check(n>=0 && m>=n+k && k>=2);
    for(int j=k;j>=1;--j)
        if(!seen(m+j,n,k) || !seen(n+j,m,k))return;
    throw logic_error("equal LCMs");
}

struct Tests {
    Z smooth=0,rough=0,maxM=0,total=0;
    int maxK=0;
    void test(Z m,int k,const int *h) {
        Z g=0;
        int j0=0;
        for(int j=k;j>=1;--j) if(h[j]>18*k) {
            g=gcd(g,m+j);
            if(g==1)return;
            j0=j;
        }
        if(g==0) {
            ++smooth;
            maxM=max(maxM,m);
            maxK=max(maxK,k);
            // Use every earlier start. Skip if its last term is absent
            // even at a single prime-power level of the later LCM.
            for(Z n=0;n<=m-k;n++) if(seen(n+k,m,k))unequal(n,m,k);
            return;
        }
        ++rough;
        Z y=m+j0;
        for(int s=2;s<=72;s++) if(g%s==0) {
            for(int t=1;t<s;t++) if(gcd(t,s)==1) {
                Z x=(t*y)/s;
                for(int i=1;i<=k;i++) {
                    Z n=x-i;
                    if(n<0 || n>m-k)continue;
                    // Under alignment the maximum is attained at
                    // opposite endpoints. There is at least one match.
                    int a=s*(i-1)+t*(k-j0);
                    int b=s*(k-i)+t*(j0-1);
                    if(a>18*(k-1) || b>18*(k-1))continue;
                    ++total;
                    unequal(n,m,k);
                }
            }
        }
    }
    void segment(Z from,Z to) {
        int len=int(to-from)+bound+1;
        vector<Z> left(len);
        vector<int> height(len,1);
        vector<bool> primeFlag(len,false);
        iota(left.begin(),left.end(),from);
        for(int p:prime) {
            if(p>maxp)break;
            int start=int(((from+p-1)/p)*p-from);
            for(int j=start;j<len;j+=p) {
                Z pe=p;
                left[j]/=p;
                while(left[j]%p==0 && pe<=maxp) {
                    left[j]/=p;
                    pe*=p;
                }
                height[j]=max(height[j],int(min(pe,Z(maxp+1))));
            }
        }
        for(int i=0;i<len;i++) {
            if(left[i]>1)height[i]=maxp+1;
            if(from+i<200000+bound) {
                Z y=from+i;
                bool possible=true;
                for(int p:prime) {
                    if(p*p>y)break;
                    if(y%p==0) {possible=false;break;}
                }
                primeFlag[i]=possible;
            }
        }
        for(Z m=from;m<to;m++) {
            int start=int(m-from);
            const int *h=height.data()+start;
            if(h[1]>maxp && h[2]>maxp)continue;
            int limit=int(min(m,Z(bound)));
            if(m<200000) {
                int j=limit;
                for(;j>0;--j) if(primeFlag[start+j])limit=j-1;
            }
            for(int lo=2;lo<=limit;lo*=2) {
                int hi=min(limit,2*lo-1);
                // Every term below is present and rough for the whole band.
                Z d=0;
                for(int j=1;j<=lo && d!=1;j++) if(h[j]>18*hi)d=gcd(d,m+j);
                if(d!=1)for(int k=lo;k<=hi;k++)test(m,k,h);
            }
        }
    }
};
}
int main(int argc,char **argv) {
    using namespace alt;
    check(argc==1 || argc==3);
    Z lo=argc==1?2:stoll(argv[1]),hi=argc==1?stop:stoll(argv[2]);
    check(2<=lo && lo<hi && hi<=stop);
    Tests t;
    for(Z a=lo;a<hi;a+=step)t.segment(a,min(a+step,hi));
    cout<<lo<<" "<<hi<<" "<<t.smooth<<" "<<t.maxM<<" "<<t.maxK<<" "
        <<t.rough<<" "<<t.total<<endl;
    return cout.good()?0:1;
}
