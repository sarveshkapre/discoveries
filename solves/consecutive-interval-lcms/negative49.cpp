// Small deterministic oracles for both implementations.
#define main grid_entry
#include "grid49.cpp"
#undef main
#define main second_entry
#include "second49.cpp"
#undef main

using namespace std;
using Z=int64_t;

Z height(Z z) {
    Z ans=1;
    for(Z p=2;p*p<=z;++p) if(z%p==0) {
        Z c=1;
        do { z/=p;c*=p; } while(z%p==0);
        ans=max(c,ans);
    }
    return max(ans,z);
}

template<class Test>
void rejects(Test f) {
    bool rejected=false;
    try { f(); } catch (const logic_error &) { rejected=true; }
    grid::require(rejected);
}

int main() {
    using grid::require;
    rejects([] { grid::scan(0,10); });
    rejects([] { grid::scan(20,20); });
    rejects([] { grid::scan(20,grid::Limit+1); });
    rejects([] { grid::Counts c; c.compare(0,1,5); });
    rejects([] { alt::unequal(0,1,5); });
    auto powers=grid::prime_powers();
    vector<int> need;
    auto isprime=[](Z x) {
        for(Z p=2;p*p<=x;p++) if(x%p==0)return false;
        return x>=2;
    };
    for(Z z:vector<Z>{2,199920,200000,grid::Limit-12}) {
        grid::sieve(z,396,powers,need);
        for(int j=0;j<396;++j) {
            Z q=height(z+j);
            require(need[j]==min(Z(383),(q+17)/18));
        }
    }
    for(Z x=0;x<=40;++x) for(int k=1;k<=10;++k) {
        Z L=1;
        for(int i=1;i<=k;i++) L=lcm(L,x+i);
        for(Z y=1;y<=750;y++) {
            require(grid::divides_block(y,x,k)==(L%y==0));
            require(alt::seen(y,x,k)==(L%y==0));
        }
    }
    // Exhaust k individually, without jumping or grouping.
    for(Z start:vector<Z>{2,197,32760,65431,199957,200000,grid::Limit-137}) {
        Z end=start+137;
        auto a=grid::scan(start,end);
        alt::Tests b;
        b.segment(start,end);
        Z smooth=0,rough=0,checks=0;
        vector<Z> top;
        for(int i=0;i<137+383;++i) top.push_back(height(start+i));
        for(Z m=start;m<end;m++) {
            for(int k=2;k<=m && k<=382;k++) {
                Z g=0,y=0;
                bool prime=false;
                for(int j=1;j<=k;j++) {
                    Z h=top[int(m-start)+j];
                    if(m<200000 && h==m+j && isprime(m+j))
                        prime=true;
                    if(h>18*k) {g=gcd(g,m+j);y=m+j;}
                }
                if(prime || g==1)continue;
                if(!g) {++smooth;continue;}
                ++rough;
                for(int s=2;s<=72;s++) if(g%s==0)
                    for(int t=1;t<s;t++) if(gcd(s,t)==1) {
                        Z x=(y/s)*t;
                        for(Z n=x-k;n<x;n++) if(n>=0 && n+k<=m) {
                            Z H=0;
                            for(int l:{1,k}) for(int r:{1,k}) {
                                Z diff=s*(n+l)-t*(m+r);
                                H=max(H,max(diff,-diff));
                            }
                            checks+=H<=18*(k-1);
                        }
                    }
            }
        }
        require(a.smooth==smooth && b.smooth==smooth);
        require(a.rough==rough && b.rough==rough);
        require(a.aligned==checks && b.total==checks);
    }
    cout<<"Grid checks passed for seven segments and four height windows.\n";
    return 0;
}
