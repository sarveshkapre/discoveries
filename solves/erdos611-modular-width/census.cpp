// Exact census of covers of maximal independent sets.
// The graph order is at most nine. All active matrices are binary.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

namespace quotient {
using std::vector;
using std::cout;
using I=long long;
constexpr int N=9;
using Family=vector<int>;

int pop(int x) {return __builtin_popcount(x);}
int low(int x) {return __builtin_ctz(x);}
int bit(int i) {return 1<<i;}
void require(bool b) { if (!b) throw std::logic_error("census check"); }

struct Graph {
    int n;
    std::array<int,N> adj{};
    Graph(int size,std::uint64_t bits):n(size) {
        for (int j=1;j<n;j++) for(int i=0;i<j;i++,bits>>=1)
            if (bits&1) {adj[i]|=bit(j);adj[j]|=bit(i);}
    }
    Family supports() const {
        Family out;
        for (int b=1;b<bit(n);b++) {
            int dom=b;
            for(int sub=b;sub;sub&=sub-1) {
                int a=adj[low(sub)];
                if(a&b) {dom=-1;break;}
                dom|=a;
            }
            if(dom==bit(n)-1) out.push_back(b);
        }
        require(!out.empty());
        return out;
    }
};

// Extend representatives by one vertex in every way. Each graph has
// one such parent after deleting a vertex. Refine by neighbor counts,
// then minimize the full edge word over cell-preserving orders.
using Word=std::uint64_t;
Word canonical(const Graph &g) {
    int n=g.n;
    int groups[N]={bit(n)-1},len=1;
    while(true) {
        int next[N]{},m=0;
        for(int j=0;j<len;j++) {
            std::array<std::pair<Word,int>,N> profile;
            int k=0;
            for(int s=groups[j];s;s&=s-1) {
                int i=low(s);Word value=0;
                for(int h=0;h<len;h++)
                    value=16*value+pop(g.adj[i]&groups[h]);
                profile[k++]={value,i};
            }
            std::sort(profile.begin(),profile.begin()+k);
            for(int h=0;h<k;h++) {
                if(!h||profile[h].first!=profile[h-1].first)++m;
                next[m-1]|=bit(profile[h].second);
            }
        }
        if(len==m)break;
        len=m;
        std::copy_n(next,len,groups);
    }
    int perm[N]={};
    Word best=~Word(0);
    auto rec=[&](auto &&self,int j,int k,Word code)->void {
        if(j==len) {best=std::min(best,code);return;}
        if(!groups[j]){self(self,j+1,k,code);return;}
        for(int s=groups[j];s;s&=s-1) {
            int a=low(s);
            bool first=true;
            for(int t=groups[j]&(bit(a)-1);t;t&=t-1) {
                int b=low(t);
                if(!((g.adj[a]^g.adj[b])&~(bit(a)|bit(b)))){first=false;break;}
            }
            if(!first) continue;
            Word image=code;
            for(int i=0;i<k;i++)
                if(g.adj[a]&bit(perm[i])) image|=Word(1)<<(k*(k-1)/2+i);
            perm[k]=a;
            groups[j]^=bit(a);
            self(self,j,k+1,image);
            groups[j]^=bit(a);
        }
    };
    rec(rec,0,0,0);
    require(best!=~Word(0));
    return best;
}
std::set<Word> layer(const std::set<Word> &old,int n) {
    std::set<Word> out;
    for(Word code:old) for(int add=0;add<bit(n-1);add++)
        out.insert(canonical(Graph(n,code|(Word(add)<<((n-1)*(n-2)/2)))));
    return out;
}

using Point=vector<int>; // numerator for each coordinate, then denominator

Point solution(const Family &rows) {
    int n=int(rows.size());
    I A[N][N+1]{};
    for(int i=0;i<n;i++) {
        for(int j=0;j<n;j++) A[i][j]=(rows[i]>>j)&1;
        A[i][n]=1;
    }
    // Fraction-free elimination. Products use signed 64-bit temporaries.
    I d=1;
    for(int j=0;j<n;j++) {
        int k=j;
        while(k<n && !A[k][j]) ++k;
        if(k==n) return {};
        if(k!=j) std::swap(A[k],A[j]);
        I t=A[j][j];
        for(int i=0;i<n;i++) if(i!=j) {
            for(int c=0;c<=n;c++) if(c!=j) {
                I v=t*A[i][c]-A[i][j]*A[j][c];
                require(v%d==0);
                A[i][c]=v/d;
                require(-19683<=A[i][c] && A[i][c]<=19683);
            }
            A[i][j]=0;
        }
        d=t;
    }
    Point result;
    int scale=int(d>0?d:-d);
    int g=scale;
    for(int i=0;i<n;i++) {
        require(A[i][i]==d);
        int t=int(d>0?A[i][n]:-A[i][n]);
        if(t<=0 || t>=scale) return {};
        g=std::gcd(g,t);
        result.push_back(t);
    }
    result.push_back(scale);
    for(int &x:result)x/=g;
    return result;
}

int total(const Point &x,int e) {
    int v=0;
    for(;e;e&=e-1)v+=x[low(e)];
    return v;
}

std::set<Point> fractional(int k,const Family &H) {
    Family eq;
    std::set<Point> found;
    auto comb=[&](auto &&self,int i,int left)->void {
        if(left==0) {
            auto x=solution(eq);
            if(x.empty())return;
            for(int e:H)if(total(x,e)<x.back())return;
            found.insert(x);
            return;
        }
        for(;i+left<=int(H.size());i++) {
            eq.push_back(H[i]);
            self(self,i+1,left-1);
            eq.pop_back();
        }
    };
    comb(comb,0,k);
    return found;
}

bool hits(int b,const Family &h) {
    for(int e:h)if(!(b&e))return false;
    return true;
}
Family covers(int n,const Family &h) {
    Family out;
    for(int b=1;b<bit(n);b++) if(hits(b,h)) {
        bool keep=true;
        for(int x=b;x;x&=x-1) if(hits(b^(x&-x),h)){keep=false;break;}
        if(keep)out.push_back(b);
    }
    return out;
}

// A failed multiset search is inconclusive. Instead check every
// vertex of the opposite cover polyhedron. This fallback is small
// enough to avoid caching or any search for integral mixtures.
bool opposite(int n,const Family &h,const Point &pt,int mode) {
    int d=pt.back(), denom=(mode==1?6:2)*d;
    Point cap;
    for(int i=0;i<n;i++) {
        int u=pt[i];
        cap.push_back(mode==1 ? std::min({9*u,6*u+d,2*d+4*u}) : std::min(3*u,d+u));
    }
    auto dual=covers(n,h);
    require(covers(n,dual)==h);
    for(int u=1;u<bit(n);u++) {
        if(!hits(u,dual))continue;
        int ones=0;
        for(int e:dual) if(pop(e&u)==1) ones|=e&u;
        int needed=denom-total(cap,ones);
        if(needed<=0) continue;
        int rest=u^ones;
        if(!rest)return false;
        Family core;
        Point price;
        for(int z=rest;z;z&=z-1)price.push_back(cap[low(z)]);
        for(int e:dual) if(!(e&ones)) {
            int b=0;
            for(int z=e&rest;z;z&=z-1)b|=bit(pop(rest&((z&-z)-1)));
            require(pop(b)>=2);
            core.push_back(b);
        }
        std::sort(core.begin(),core.end());
        core.erase(std::unique(core.begin(),core.end()),core.end());
        Family minimal;
        for(int a:core) {
            bool keep=true;
            for(int b:core) if(a!=b && !(b&~a)) {keep=false;break;}
            if(keep) minimal.push_back(a);
        }
        int r=pop(rest);
        if(r<3||r>int(minimal.size())) continue;
        for(const auto &v:fractional(r,minimal)) {
            I cost=0;
            for(int j=0;j<r;j++)cost+=I(price[j])*v[j];
            if(cost<I(needed)*v.back())return false;
        }
    }
    return true;
}

struct Census {
    bool dual=false;
    I graphs=0,cores=0,fractionalCores=0,points=0,fails=0,extra=0;
    std::map<Point,I> patterns;
    std::map<Family,std::set<Point>> cache;

    // Seek a finite multiset of covers with prescribed upper bounds.
    // Success is verified directly. Failure gives no mathematical conclusion.
    static bool certify(int n,const Family &h,const Point &pt,int mode) {
        int d=pt.back(),count=(mode==1?6:mode==2?2:3)*d;
        Point cap;
        for(int i=0;i<n;i++) {
            int x=pt[i];
            if(mode==2) cap.push_back(std::min(3*x,d+x));
            else if(mode==1)cap.push_back(std::min({9*x,6*x+d,2*d+4*x}));
            else cap.push_back(std::min(4*x,d+2*x));
        }
        int g=count;
        for(int x:cap)g=std::gcd(g,x);
        count/=g;
        for(int &x:cap)x/=g;
        Family sets=covers(n,h), answer;
        auto remain=cap;
        int steps=0;
        auto search=[&](auto &&self,int left,int first)->bool {
            if(++steps>20000)return false;
            if(!left)return true;
            int forbidden=0;
            for(int j=0;j<n;j++) if(!remain[j])forbidden|=bit(j);
            for(int i=first;i<int(sets.size());i++) {
                int b=sets[i];
                if(b&forbidden)continue;
                for(int s=b;s;s&=s-1)--remain[low(s)];
                answer.push_back(b);
                if(self(self,left-1,i))return true;
                answer.pop_back();
                for(int s=b;s;s&=s-1)++remain[low(s)];
            }
            return false;
        };
        if(!search(search,count,0))return false;
        require(int(answer.size())==count);
        for(int b:answer) {
            require(hits(b,h));
            for(int s=b;s;s&=s-1) require(--cap[low(s)]>=0);
        }
        return true;
    }

    void record(int n,const Family &h) {
        ++graphs;
        for(int u=1;u<bit(n);u++) {
            Family edges;
            int ones=0;
            bool ok=true;
            for(int e:h) {
                int b=e&u;
                if(!b){ok=false;break;}
                if(pop(b)==1)ones|=b;
                edges.push_back(b);
            }
            if(!ok)continue;
            int f=u^ones,k=pop(f);
            if(k<3)continue;
            Family simple;
            int used=0;
            for(int b:edges) {
                if(b&ones)continue;
                bool keep=true;
                for(int a:edges) if(a!=b && !(a&~b)){keep=false;break;}
                if(!keep)continue;
                used|=b;
                int c=0;
                for(int z=b;z;z&=z-1)c|=bit(pop(f&((z&-z)-1)));
                simple.push_back(c);
            }
            if(used!=f||int(simple.size())<k)continue;
            std::sort(simple.begin(),simple.end());
            simple.erase(std::unique(simple.begin(),simple.end()),simple.end());
            if(int(simple.size())<k)continue;
            ++cores;
            auto [it,fresh]=cache.try_emplace(simple);
            if(fresh)it->second=fractional(k,simple);
            if(!it->second.empty())++fractionalCores;
            for(auto x:it->second) {
                ++points;
                int mode=dual&&n>=8?2:1;
                require(n>=5);
                if(n==5) {
                    require(k==5 && x==Point{1,1,1,1,1,dual?3:2});
                    auto sets=covers(k,simple);
                    require(sets.size()==5);
                    for(int i=0;i<5;i++) {
                        int times=0;
                        for(int b:sets)times+=(b>>i)&1;
                        require(times==(dual?2:3));
                    }
                } else if(fresh && !certify(k,simple,x,0) && !certify(k,simple,x,mode)) {
                    ++extra;
                    if(!opposite(k,simple,x,mode)) {
                        ++fails;
                    }
                }
                std::sort(x.begin(),x.end()-1);
                ++patterns[x];
            }
        }
    }

    void report(const char *name) {
        cout<<name<<" graphs "<<graphs<<" candidates "<<cores<<" fractional "<<fractionalCores
            <<" points "<<points<<" fallback "<<extra<<" unresolved "<<fails<<"\n";
        for(const auto &[x,c]:patterns) {
            cout<<"pattern";
            for(int a:x)cout<<" "<<a;
            cout<<" multiplicity "<<c<<"\n";
        }
        cout.flush();
    }
};
void census(int n,const std::set<Word> &codes) {
    Census primal,dual;
    dual.dual=true;
    for(Word code:codes) {
        Family h=Graph(n,code).supports(),d=covers(n,h);
        require(covers(n,d)==h);
        if (primal.graphs && primal.graphs%50000==0)
            std::cerr<<"checked "<<primal.graphs<<" graphs of order "<<n<<"\n";
        primal.record(n,h);
        dual.record(n,d);
    }
    cout<<"order "<<n<<"\n";
    primal.report("primal");
    dual.report("dual");
    require(primal.graphs==dual.graphs);
    require(primal.graphs==std::array<int,10>{0,1,2,4,11,34,156,1044,12346,274668}[n]);
    require(primal.fails+dual.fails==0);
}
}
int main() {
    std::set<quotient::Word> codes{0};
    for(int n=1;n<=quotient::N;n++) {
        codes=quotient::layer(codes,n);
        std::cerr<<"generated "<<codes.size()<<" graphs of order "<<n<<"\n";
        quotient::census(n,codes);
    }
    return std::cout.good()?0:1;
}
