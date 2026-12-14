// Lower bounds for the number of faces in odd vertex-to-midpoint dissections.
// Each accepted row gives a prime and primitive root for every tested chord.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z=std::int64_t;
static bool prime(Z p) {
    if (p<3 || p%2==0) return false;
    for (Z i=3;i*i<=p;i+=2) if (p%i==0) return false;
    return true;
}
static Z power(Z a,Z n,Z p) {
    Z v=1;
    for (;n;n/=2,a=a*a%p) if(n&1) v=v*a%p;
    return v;
}
static bool exact_order(Z w,int N,Z p) {
    if (power(w,N,p)!=1) return false;
    for (int i=1;i<N;++i) if (N%i==0 && power(w,i,p)==1) return false;
    return true;
}
struct Point { Z x,y; };
struct Chart {
    Z p,w;
    std::vector<Point> P;
    Chart(int N,Z previous) : P(2*N) {
        p=((previous-1)/N+1)*N+1;
        while (!prime(p)) p+=N;
        if (p>1500000000) throw std::overflow_error("field too large");
        for (Z a=2;;++a) {
            w=power(a,(p-1)/N,p);
            if (exact_order(w,N,p)) break;
        }
        const Z iw=power(w,N-1,p), half=(p+1)/2;
        Point u={1,1};
        for (int j=0;j<N;++j) {
            P[2*j]=u;
            Point v={u.x*w%p,u.y*iw%p};
            P[2*j+1]={(u.x+v.x)*half%p,(u.y+v.y)*half%p};
            u=v;
        }
    }
    Z area(Point a,Point b,Point c) const {
        Z d=((b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x))%p;
        return d<0?d+p:d;
    }
};
struct Row { int t,singles,pairs; Z prime,root; };
static bool test(int N,int t,const Chart& f,Row& row) {
    const int n=(N-1)/2;
    const Z p=f.p;
    std::vector<Z> values;
    // Chord (0,t). The other chord has endpoints 2a and 2b+1
    // on opposite open arcs. Remove exactly the known central crossing.
    for (int a=1;a<N;++a) for (int b=0;b<N;++b) {
        if (b==a || (b+1)%N==a || b==t) continue;
        if ((2*a<2*t+1)==(2*b+1<2*t+1)) continue;
        if (t==n && b==(a+n)%N) continue;
        auto x=f.P[2*a],y=f.P[2*b+1];
        Z u=f.area(x,y,f.P[0]),v=f.area(x,y,f.P[2*t+1]);
        if (u==v) return false;  // reject the entire chart for this chord
        values.push_back(u*power((p+u-v)%p,p-2,p)%p);
    }
    std::sort(values.begin(),values.end());
    int singles=0,pairs=0;
    for (std::size_t i=0,j;i<values.size();i=j) {
        j=i+1;
        while (j<values.size() && values[j]==values[i]) ++j;
        if (j-i>2) return false;
        if (j-i==1) ++singles; else ++pairs;
    }
    // This filter only selects a useful chart. The final lower bound
    // depends solely on the actual bucket counts.
    if (pairs!=(t==n?n*(n-1):2*std::min(t,N-1-t))) return false;
    row={t,singles,pairs,p,f.w};
    return true;
}
static bool certify(int N) {
    const Z n=N/2;
    std::vector<Chart> fields;
    std::vector<Row> rows;
    Z S=0,T=0;
    for (int t=1;t<N-1;++t) {
        Row row={};
        bool found=false;
        for (int j=0;j<64 && !found;++j) {
            if (j==int(fields.size())) {
                const Z prev=fields.empty()?1000000000:fields.back().p;
                fields.emplace_back(N,prev);
            }
            found=test(N,t,fields[j],row);
        }
        if (!found) {std::cerr<<"inconclusive N="<<N<<" t="<<t<<'\n';return false;}
        rows.push_back(row); S+=row.singles; T+=row.pairs;
    }
    const Z pairs=Z(N)*N*(N-1)*(N-2)/6;
    if (N*(S+2*T+N-1)!=2*pairs) return false;
    const Z lower6=6*(1+Z(N)*(N-2)+N-1)+N*(3*S+4*T);
    const Z upper6=2*n*N*(4*n*n-3*n+5);
    if (lower6!=upper6 || lower6%6) return false;
    for (auto a:rows) std::cout<<N<<','<<a.t<<','<<a.prime<<','<<a.root<<','
                              <<a.singles<<','<<a.pairs<<'\n';
    std::cerr<<N<<' '<<lower6/6<<' '<<fields.size()<<'\n';
    return true;
}
int main(int argc,char **argv) {
    const int first=argc>=2?std::stoi(argv[1]):3;
    const int last=argc>=3?std::stoi(argv[2]):131;
    if (first<3 || first%2==0 || last<first || last%2==0 || last>1001) return 2;
    std::cout<<"N,t,p,w,singletons,pairs\n";
    for (int N=first;N<=last;N+=2) if (!certify(N)) return 1;
    return !std::cout;
}
