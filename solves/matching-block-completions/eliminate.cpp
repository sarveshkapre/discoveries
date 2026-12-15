// Elimination for seven observed cycles. The only input is the representative
// list from truth.cpp. This program has no circuit search code.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Id=uint32_t;
constexpr int k=7;
constexpr int total=18643560; // binomial(40,7)
constexpr Id unseen=~Id(0);
int lo(Mask s) { return __builtin_ctzll(s); }
int countOf(Mask s) { return __builtin_popcountll(s); }
Mask bit(int i) { return Mask(1)<<i; }
void check(bool ok) { if (!ok) throw runtime_error("invariant failed"); }

Mask board;
int positions[40], choose[41][k+1], contribution[k+1][64];
int perm[32][64], undo[32][64];
Mask image[32][8][256], rows[256], cols[256];

void initialize() {
    int n=0;
    for (int i=0;i<64;i++) {
        int delta=(8+i%8-i/8)%8;
        if (2<=delta && delta<=6) {
            board|=bit(i);
            positions[n++]=i;
        }
    }
    check(n==40);
    for (int i=0;i<=40;i++) {
        choose[i][0]=1;
        if (i) for (int j=1;j<=k;j++)
            choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
    }
    check(choose[40][k]==total);
    for (int p=0;p<40;p++) for (int j=1;j<=k;j++)
        contribution[j][positions[p]]=choose[p][j];
    for (int t=0;t<32;t++) {
        Mask fixed=0;
        for (int i=0;i<64;i++) {
            int x=i/8,y=i%8;
            if (t&16) swap(x,y);
            int sign=t&8 ? -1 : 1;
            int a=(8+(t%8)+sign*x)%8, b=(8+(t%8)+sign*y)%8;
            perm[t][i]=8*a+b;
            undo[t][8*a+b]=i;
            if (bit(i)&board) fixed|=bit(8*a+b);
        }
        check(fixed==board);
        for (int i=0;i<64;i++) check(undo[t][perm[t][i]]==i);
        for (int i=0;i<8;i++) for (int a=0;a<256;a++)
            for (int j=0;j<8;j++) if (a>>j&1)
                image[t][i][a]|=bit(perm[t][8*i+j]);
    }
    for (int x=0;x<256;x++) for (int j=0;j<8;j++) if (x>>j&1) {
        rows[x]|=Mask(255)<<(8*j);
        cols[x]|=0x0101010101010101ULL<<j;
    }
}
Mask moveMask(Mask s,int t) {
    Mask out=0;
    for (int i=0;i<8;i++) out|=image[t][i][(s>>(8*i))&255];
    return out;
}
int indexOf(Mask s) {
    int r=0;
    for (int j=1;j<=k;j++) {
        r+=contribution[j][lo(s)];
        s&=s-1;
    }
    return r;
}

// Does the supplied edge set join the two ends of edge i?
bool joins(Mask edges,int i) {
#ifdef SIMPLE_BFS
    int reached=1<<(i/8);
    for (;;) {
        int next=reached;
        for (Mask v=edges;v;v&=v-1) {
            int e=lo(v), endpoints=(1<<(e/8))|(1<<(8+e%8));
            if (reached&endpoints) next|=endpoints;
        }
        if (next==reached) return (reached>>(8+i%8))&1;
        reached=next;
    }
#else
    int left=1<<(i/8),right=0;
    for (;;) {
        Mask hits=edges&rows[left];
        hits|=hits>>32;
        hits|=hits>>16;
        hits|=hits>>8;
        int more=hits&255;
        if (more>>(i%8)&1) return true;
        if (right==more) return false;
        right=more;
        Mask z=edges&cols[right];
        z|=z>>4;
        z|=z>>2;
        z|=z>>1;
        // Collect one bit per row. No two summands at a given byte
        // contribute to the same bit of their destination.
        left=((z&0x0101010101010101ULL)*0x0102040810204080ULL)>>56;
    }
#endif
}

struct Paths {
    array<Mask,k> value{};
    Mask &at(Mask d,int e) { return value[countOf(d&(bit(e)-1))]; }
    bool live() const { return value[0]!=0; }
};
vector<Id> orbit(total,unseen);
vector<Mask> rep(1,0);
void registerOrbit(Mask s,Id id) {
    check(countOf(s)==k && !(s&~board));
    for (int t=0;t<32;t++) {
        Mask y=moveMask(s,t);
        check(s<=y);
        Id &slot=orbit[indexOf(y)];
        check(slot==unseen || slot/32==id);
        slot=32*id+t;
    }
}

void enumerate() {
    Mask s;
    int good=0;
    while (cin>>hex>>s) {
        check(countOf(s)==k && !(s&~board) && orbit[indexOf(s)]==unseen);
        registerOrbit(s,0);
        good++;
    }
    check(cin.eof());
    int processed=0, withoutCircuit=0;
    // Increasing seven-subsets, compressed to the forty allowed positions.
    for (Mask q=(bit(k)-1);q<bit(40);) {
        s=0;
        for (Mask t=q;t;t&=t-1) s|=bit(positions[lo(t)]);
        check(indexOf(s)==processed);
        Id tag=orbit[processed];
        if (tag==unseen) {
            registerOrbit(s,Id(rep.size()));
            rep.push_back(s);
            tag=orbit[processed];
        }
        if (tag/32) {
            check(moveMask(rep[tag/32],tag%32)==s);
            withoutCircuit++;
        }
        processed++;
        Mask low=q&-q, carried=q+low;
        q=carried|(((q^carried)>>2)/low);
    }
    check(processed==total);
    cout<<processed<<" seven-subsets, "<<good<<" certified orbits, "
        <<rep.size()-1<<" other orbits covering "<<withoutCircuit<<" sets"<<endl;
}

Paths initial(Mask d) {
    Paths out;
    for (Mask rest=d;rest;rest&=rest-1) {
        int i=lo(rest);
        Mask others=d^bit(i), allow=0;
        for (Mask f=board^d;f;f&=f-1)
            if (orbit[indexOf(others|(f&-f))]/32) allow|=f&-f;
        out.at(d,i)=allow;
    }
    return out;
}

using Table=vector<Paths>;
bool possible(Table &before,Mask d,Paths &p,int i,int j) {
    Mask y=d^bit(i)^bit(j);
    Id tag=orbit[indexOf(y)], h=tag/32;
    int t=tag%32;
    if (!h || !before[h].live()) return false;
    auto allowed=[&](int e) {
        return moveMask(before[h].at(rep[h],undo[t][e]),t);
    };
    Mask reverse=allowed(j);
    if (!(reverse&bit(i))) return false;
    if (!joins((p.at(d,i)&reverse)|bit(j),i)) return false;
    for (Mask rem=d^bit(i);rem;rem&=rem-1) {
        int e=lo(rem);
        Mask u=p.at(d,e),v=allowed(e);
        if ((u&bit(j)) && (v&bit(i))) continue;
        if (!joins(u&v,e)) return false;
    }
    return true;
}
Paths step(Table &before,Id id) {
    Mask d=rep[id];
    Paths &p=before[id], out;
    if (!p.live()) return out;
    for (Mask v=d;v;v&=v-1) {
        int i=lo(v);
        Mask keep=0;
        for (Mask f=p.at(d,i);f;f&=f-1)
            if (possible(before,d,p,i,lo(f))) keep|=f&-f;
        if (!joins(keep,i)) return {};
        out.at(d,i)=keep;
    }
    return out;
}
int main() {
    initialize();
    enumerate();
    Table before(rep.size()), after(rep.size());
    for (Id i=1;i<rep.size();i++) before[i]=initial(rep[i]);
    // The round limit is only a runtime guard. A nonempty family fails.
    for (int pass=1;pass<=60;pass++) {
        size_t live=0, links=0;
        for (Id i=1;i<rep.size();i++) {
            after[i]=step(before,i);
            if (after[i].live()) {
                live++;
                for (Mask v:after[i].value) links+=countOf(v);
            }
        }
        cout<<pass<<" "<<live<<" "<<links<<endl;
        if (live==0) {
            cout<<"Empty family. Every observation of cycle rank seven has a covered basis."<<endl;
            return 0;
        }
        before.swap(after);
    }
    cerr<<"Inconclusive. Nonempty family after the round limit.\n";
    return 1;
}
