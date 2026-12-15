// Exhaust the small range in the two-block LCM argument.
// Every interval is [m+1,m+k]. The upper bound on m is exclusive.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace grid {
using namespace std;
using Z=int64_t;
constexpr int R=18,K=382,D=R*K, Tile=1<<15;
constexpr Z Limit=15000000000LL;
void require(bool ok) { if (!ok) throw logic_error("invalid computation"); }
using List=vector<pair<int,int>>;

List prime_powers() {
    List powers;
    bool composite[D+1]{};
    for (int p=2;p<=D;p++) if(!composite[p]) {
        for(int j=2*p;j<=D;j+=p) composite[j]=true;
        for(Z q=p;q<=D;q*=p) powers.emplace_back(int(q),p);
    }
    sort(powers.begin(),powers.end());
    return powers;
}

// Process powers q in increasing order. At a multiple y of q=p^r,
// the product gains one factor p. Thus it first reaches y at the
// largest prime power dividing y. Products divide y at every stage.
void sieve(Z base,int n,const List &powers,vector<int> &need) {
    vector<Z> prod(n,1);
    need.assign(n,K+1);
    for(auto [q,p]:powers) {
        int left=int((q-base%q)%q);
        for(int i=left;i<n;i+=q) {
            prod[i]*=p;
            if(prod[i]==base+i) need[i]=(q+R-1)/R;
        }
    }
}

bool divides_block(Z z,Z m,int k) {
    Z part=1;
    for(int j=1;j<=k && part!=z;j++) part=lcm(part,gcd(z,m+j));
    return part==z;
}

struct Counts {
    Z windows=0,smooth=0,largest=0,rough=0,aligned=0,checked=0;
    int maxLength=0;

    void compare(Z n,Z m,int k) {
        require(n>=0 && n+k<=m);
        ++checked;
        for(int j=1;j<=k;j++)
            if(!divides_block(n+j,m,k) || !divides_block(m+j,n,k))return;
        cerr<<"collision "<<n<<" "<<m<<" "<<k<<endl;
        throw logic_error("collision");
    }

    void no_large(Z m,int k,const List &powers) {
        ++smooth;
        largest=max(largest,m);
        maxLength=max(maxLength,k);
        // A prime power q in the later window must occur in the earlier
        // one. Generate every possible earlier window using the largest.
        int q=1;
        for(auto it=powers.rbegin();it!=powers.rend();++it) {
            int u=it->first;
            if(u>R*k) continue;
            if((m+k)/u!=m/u) { q=u;break; }
        }
        require(q>=2);
        if (q<=k) {
            for(Z n=0;n<=m-k;n++) compare(n,m,k);
        } else {
            for(Z x=q;x<=m;x+=q)
                for(Z n=max(Z(0),x-k);n<=min(m-k,x-1);n++) compare(n,m,k);
        }
    }

    void with_large(Z m,int k,Z g,Z y) {
        ++rough;
        // If H <= 18(k-a), all rough terms y are aligned to x=(t/s)y.
        // This forces s|g and s(k-1)<=36k. Include all potential x.
        require(y>m && y<=m+k && g>1);
        for(int s=2;s*(k-1)<=2*R*k;s++) if(g%s==0) {
            for(int t=1;t<s;t++) if(gcd(s,t)==1) {
                Z x=(y/s)*t;
                Z lo=max(Z(0),x-k),hi=min(m-k,x-1);
                for(Z n=lo;n<=hi;n++) {
                    Z H=max(s*(n+k)-t*(m+1),t*(m+k)-s*(n+1));
                    if(H<=R*(k-1)) {
                        ++aligned;
                        compare(n,m,k);
                    }
                }
            }
        }
    }

    void visit(Z m,int limit,const int *need,const List &powers) {
        windows+=limit-1;
        // need[j-1] is the first length at which the term m+j is
        // smooth enough. Otherwise it must be aligned. Two consecutive
        // rough terms already have gcd one.
        int k=max(2,min(need[0],need[1]));
        while(k<=limit) {
            Z g=0,y=0;
            int next=limit+1;
            for(int j=1;j<=k;j++) if(need[j-1]>k) {
                g=gcd(g,m+j);
                y=m+j;
                next=min(next,need[j-1]);
                if(g==1)break;
            }
            if(g==1) {
                // This same prefix of rough terms survives up to next-1.
                k=next;
            } else {
                if (!g) no_large(m,k,powers);
                else with_large(m,k,g,y);
                ++k;
            }
        }
    }
    void print(Z first,Z end) const {
        cout<<first<<" "<<end<<" "<<windows<<" "<<smooth<<" "<<largest<<" "
            <<maxLength<<" "<<rough<<" "<<aligned<<" "<<checked<<endl;
    }
};

Counts scan(Z begin,Z end) {
    require(2<=begin && begin<end && end<=Limit);
    List powers=prime_powers();
    Counts counts;
    vector<int> need;
    // A prime in the second block rules out equality immediately.
    // Only small starts use this optional shortcut.
    constexpr int cutoff=200000;
    vector<bool> prime(cutoff+K+1,true);
    for(int p=2;p*p<=cutoff+K;p++) if(prime[p])
        for(int j=p*p;j<=cutoff+K;j+=p) prime[j]=false;
    for(Z start=begin;start<end;start+=Tile) {
        Z stop=min(start+Tile,end);
        sieve(start+1,int(stop-start)+K,powers,need);
        for(Z m=start;m<stop;m++) {
            int limit=int(min(m,Z(K)));
            if(m<cutoff) {
                for(int j=1;j<=limit;j++) if(prime[m+j]) {
                    counts.windows+=limit-max(2,j)+1;
                    limit=j-1;
                    break;
                }
            }
            if(limit>=2) counts.visit(m,limit,need.data()+(m-start),powers);
        }
    }
    Z expected=0;
    for(int k=2;k<=K;k++) expected+=max(Z(0),end-max(begin,Z(k)));
    require(counts.windows==expected);
    return counts;
}
}
int main(int argc,char **argv) {
    using namespace grid;
    require(argc==1 || argc==3);
    Z begin=argc==1?2:stoll(argv[1]),end=argc==1?Limit:stoll(argv[2]);
    scan(begin,end).print(begin,end);
    return std::cout.good()?0:1;
}
