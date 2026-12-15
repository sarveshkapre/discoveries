// Pairwise balanced designs on 13 points. C++17, Clang or GCC.
// We store the large blocks. Every uncovered pair is a block as well.
// Canonicalization is only used to merge literal copies after relabeling.
// No partial hash or solver verdict is accepted as a coloring.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
namespace efl {
using Mask=uint16_t;
using Word=uint64_t;
const int N=13, All=(1<<N)-1;
const int Max=26;
int sizeOf(int t) { return __builtin_popcount(t); }
int first(int t) { return __builtin_ctz(t); }
int bit(int i) { return 1<<i; }
void ensure(bool ok) { if (!ok) throw runtime_error("check failed"); }
using Blocks=array<Mask,Max>;
using Vector=array<int,N>;
using Lab=array<int,N>;

struct Family {
    Blocks block{};
    int t=0, saving=0;
    Vector neighbours{}, count{};
    bool compatible(int b) const {
        for (int a=b;a;a&=a-1) if (neighbours[first(a)]&b) return false;
        return true;
    }
    void add(int b) {
        ensure(t<Max && b>0 && b<=All);
        int k=sizeOf(b);
        ensure(k>=3 && compatible(b));
        block[t++]=b;
        saving+=k*(k-1)/2-1;
        for (int a=b;a;a&=a-1) {
            int i=first(a);
            neighbours[i]|=b^bit(i);
            ++count[i];
        }
    }
    void undo() {
        int b=block[--t], k=sizeOf(b);
        block[t]=0;
        saving-=k*(k-1)/2-1;
        for (int a=b;a;a&=a-1) {
            int i=first(a);
            neighbours[i]^=b^bit(i);
            --count[i];
        }
    }
    string profile() const {
        string s;
        for (int e=0;e<t;e++) {
            if (e) s+=",";
            s+=to_string(sizeOf(block[e]));
        }
        return s;
    }
};

// A wholly separate audit of the completed design, including every pair.
// The trial permutation is an aid to construction only.
bool proper(const Family &h,const Lab &lab,const Mask *paint) {
    int labels=0;
    Vector covered{}, used{};
    for (int u=0;u<N;u++) {
        if (lab[u]<0 || lab[u]>=N) return false;
        labels|=bit(lab[u]);
    }
    if (labels!=All) return false;
    int blocks=h.t;
    for (int e=0;e<h.t;e++) {
        int b=h.block[e], c=paint[e];
        if (sizeOf(b)<3 || b>All || sizeOf(c)!=1 || c>All) return false;
        for (int x=b;x;x&=x-1) {
            int u=first(x);
            if ((covered[u]&b) || (used[u]&c)) return false;
            covered[u]|=b^bit(u);
            used[u]|=c;
        }
    }
    for (int i=0;i<N;i++) for (int j=i+1;j<N;j++) if (!(covered[i]&bit(j))) {
        int c=bit((lab[i]+lab[j])%N);
        if ((used[i]|used[j])&c) return false;
        used[i]|=c; used[j]|=c;
        ++blocks;
    }
    return blocks+h.saving==78;
}

Word nextNumber(Word &x) {
    x^=x<<13; x^=x>>7; x^=x<<17; return x;
}
Lab permute(Word &state) {
    Lab a;
    for (int i=0;i<N;i++) a[i]=i;
    for (int i=N-1;i>0;i--) swap(a[i],a[nextNumber(state)%(i+1)]);
    return a;
}
struct Trial {
    Lab lab;
    array<int,All+1> image{};
    array<int,N> shift{},self{};
    Trial(Lab a):lab(a) {
        for (int i=0;i<N;i++) {
            shift[i]=lab[i];
            self[i]=bit(lab[i]);
        }
        for (int s=1;s<=All;s++)
            image[s]=image[s&(s-1)]|self[first(s)];
    }
    int unused(int i,int neighbours) const {
        int q=(image[neighbours]|self[i])<<shift[i];
        return (q&All)|(q>>N);
    }
};
vector<Trial> bank;
void initialize() {
    Word state=0x48ca5c97bde13261ULL;
    Lab a;for (int i=0;i<N;i++) a[i]=i;
    bank.reserve(256);
    bank.emplace_back(a);
    for (int u=1;u<256;u++) bank.emplace_back(permute(state));
}

// The search may miss opportunities. It must produce a positive witness.
int certify(const Family &h) {
    Word state=0x6bef9a8310281dc5ULL;
    Mask paint[Max]{}, choices[Max]{};
    int order[Max]{};
    auto attempt=[&](const Trial &p){
        Vector free;
        for (int i=0;i<N;i++) free[i]=p.unused(i,h.neighbours[i]);
        for (int e=0;e<h.t;e++) {
            int avail=All;
            for (int u=h.block[e];u;u&=u-1) avail&=free[first(u)];
            if (!avail) return false;
            choices[e]=avail;
        }
        int k=0;
        for (int e=0;e<h.t;e++) if (sizeOf(choices[e])==1) order[k++]=e;
        for (int e=0;e<h.t;e++) if (sizeOf(choices[e])!=1) order[k++]=e;
        for (int z=0;z<k;z++) {
            int e=order[z], avail=choices[e];
            for (int u=h.block[e];u;u&=u-1) avail&=free[first(u)];
            if (!avail) return false;
            int c=avail&-avail;
            paint[e]=c;
            for (int u=h.block[e];u;u&=u-1) free[first(u)]^=c;
        }
        ensure(proper(h,p.lab,paint));
        return true;
    };
    int n=0;
    for (const auto &p:bank) { ++n; if (attempt(p)) return n; }
    while (n<100000) { ++n; if (attempt(Trial(permute(state)))) return n; }
    cerr<<"No certificate, blocks";
    for (int e=0;e<h.t;e++) cerr<<" "<<h.block[e];
    cerr<<endl;
    throw runtime_error("inconclusive");
}

// Canonicalize on the points. Repeatedly refine using the multiset of
// incident block signatures. Tied non-twins are individualized. Identical
// incidence columns can be ordered arbitrarily. The leaf includes the
// full relabeled block masks, so equal keys prove isomorphism.
struct Canon {
    const Family &h;
    int incident[N]{};
    Blocks best;
    Word aut=0;
    explicit Canon(const Family &m,int marked=0):h(m) {
        best.fill(All);
        for (int e=0;e<h.t;e++) for (int x=h.block[e];x;x&=x-1)
            incident[first(x)]|=bit(e);
        Vector initial{};
        for (int x=marked;x;x&=x-1) initial[first(x)]=1;
        visit(initial,1);
    }
    void visit(Vector label,Word weight) {
        int order[N];
        for (int i=0;i<N;i++) order[i]=i;
        for (;;) {
            Word signature[N]{};
            for (int e=0;e<h.t;e++) {
                Word profile=0;
                for (int x=h.block[e];x;x&=x-1)
                    profile+=Word(1)<<(4*label[first(x)]);
                // A collision delays a split but cannot identify two leaves.
                Word v=(profile^(profile>>23))*0x9e3779b185ebca87ULL;
                v=(v^(v>>29))*0x517cc1b727220a95ULL;
                for (int x=h.block[e];x;x&=x-1) signature[first(x)]+=v;
            }
            auto less=[&](int i,int j){
                return label[i]<label[j] ||
                       (label[i]==label[j] && signature[i]<signature[j]);
            };
            sort(order,order+N,less);
            Vector refined{};
            for (int r=1;r<N;r++)
                refined[order[r]]=refined[order[r-1]]+less(order[r-1],order[r]);
            if (refined==label) break;
            label=refined;
            if (label[order[N-1]]==N-1) break;
        }
        int a=0, b=N, len=N+1;
        for (int j=0;j<N;) {
            int k=j+1;
            bool twins=true;
            while (k<N && label[order[k]]==label[order[j]]) {
                if (incident[order[k]]!=incident[order[j]]) twins=false;
                ++k;
            }
            if (!twins && k-j<len) { a=j;b=k;len=k-j; }
            j=k;
        }
        if (len<=N) {
            int level=label[order[a]];
            Vector child=label;
            for (auto &v:child) if (v>=level) ++v;
            for (int j=a;j<b;j++) {
                int u=order[j];
                bool again=false;
                for (int i=a;i<j;i++) if (incident[order[i]]==incident[u]) again=true;
                if (again) continue;
                child[u]=level;
                int equivalent=1;
                for (int i=j+1;i<b;i++) if (incident[order[i]]==incident[u]) ++equivalent;
                visit(child,weight*equivalent);
                child[u]=level+1;
            }
            return;
        }
        Vector rename;
        for (int i=0;i<N;i++) rename[order[i]]=bit(i);
        Blocks out{};
        for (int e=0;e<h.t;e++)
            for (int x=h.block[e];x;x&=x-1) out[e]|=rename[first(x)];
        sort(out.begin(),out.begin()+h.t,[](int u,int v){
            int d=sizeOf(u)-sizeOf(v);
            return d ? d>0 : u<v;
        });
        // Each tied terminal cell consists entirely of identical columns.
        int run=1;
        for (int j=1;j<N;j++) {
            if (label[order[j]]==label[order[j-1]]) weight*=++run;
            else run=1;
        }
        if (out<best) { best=out;aut=weight; }
        else if (out==best) aut+=weight;
    }
};

// A valid last block has minimum size. Within that size choose one with
// lexicographically largest multiset of point degrees, counting incidence
// with large blocks only. Keep all ties at this stage.
int strength(const Family &h,int b,int extra) {
    int s=0;
    for (int x=b;x;x&=x-1) s+=1<<(4*(h.count[first(x)]+extra));
    return s;
}
bool admissible(const Family &h,int b,int k) {
    int value=strength(h,b,1);
    for (int e=h.t-1;e>=0 && sizeOf(h.block[e])==k;e--) {
        int prior=h.block[e], other=0;
        for (int x=prior;x;x&=x-1) {
            int i=first(x);
            other+=1<<(4*(h.count[i]+((b>>i)&1)));
        }
        if (value<other) return false;
    }
    return true;
}

Word scramble(Word x) {
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
struct Traits {
    Word value[N];
    explicit Traits(const Family &h) {
        for (int i=0;i<N;i++) value[i]=1ULL<<(4*h.count[i]);
        for (int round=0;round<2;round++) {
            Word extra[N]{};
            for (int j=0;j<h.t;j++) {
                Word s=0;
                for (int q=h.block[j];q;q&=q-1) s+=value[first(q)];
                Word key=scramble(s);
                for (int q=h.block[j];q;q&=q-1) extra[first(q)]+=key;
            }
            for (int i=0;i<N;i++) value[i]=scramble(value[i]+extra[i]);
        }
    }
    Word signature(int b) const {
        Word s=0;
        for (int q=b;q;q&=q-1) s+=value[first(q)];
        return s;
    }
};


// Count labeled systems by 13! divided by the stabilizer. If the
// refinement leaves any ambiguity, count the permutations reaching
// the same canonical image, including orders within twin classes.
constexpr Word factorial=6227020800ULL;
using Wide=unsigned __int128;
string digits(Wide s) {
    string out;
    do { out+=char('0'+s%10); s/=10; } while (s);
    reverse(out.begin(),out.end());
    return out;
}
Word groupSize(const Family &h,const Traits &z) {
    for (int i=0;i<N;i++) for (int j=0;j<i;j++)
        if (z.value[i]==z.value[j]) return Canon(h).aut;
    return 1;
}
struct Stats {
    Word number=0,attempts=0;
    int worst=0;
    Wide mass=0, incoming=0, expected=0;
};
Stats stat[Max+1][79];
Word support[N+1]{};
Wide supported[N+1]{};
Word labeled(const Family &h,const Traits &z) {
    Word g=groupSize(h,z);
    ensure(g && factorial%g==0);
    return factorial/g;
}
Word score(const Family &h,const Traits &z) {
    int cost=certify(h);
    Word w=labeled(h,z);
    auto &s=stat[h.t][78-h.saving];
    s.number++;
    s.attempts+=cost;
    s.worst=max(s.worst,cost);
    s.mass+=w;
    int count=0;
    for (int e=h.t-1;e>=0 && sizeOf(h.block[e])==sizeOf(h.block[h.t-1]);e--) ++count;
    s.incoming+=w*count;
    int p=0;
    for (int d:h.count) if (d) ++p;
    ++support[p];
    supported[p]+=w;
    return w;
}
void report(ostream &out,int lo,int hi) {
    for (int t=lo;t<=hi;t++) for (int b=1;b<=78;b++) {
        const auto &s=stat[t][b];
        if (!s.number && !s.expected) continue;
        out<<"row "<<t<<" "<<b<<" "<<s.number<<" "<<s.attempts<<" "<<s.worst
            <<" "<<digits(s.mass)<<" "<<digits(s.incoming)<<" "<<digits(s.expected)<<"\n";
    }
    for (int u=0;u<=N;u++)
        out<<"support "<<u<<" "<<support[u]<<" "<<digits(supported[u])<<"\n";
    out<<"done"<<endl;
}
void sparse() {
    vector<Blocks> level(1);
    for (int t=0;t<=8;t++) {
        set<Blocks> following;
        Word legal=0, tried=0;
        for (const auto &packed:level) {
            Family h;
            for (int j=0;j<t;j++) h.add(packed[j]);
            Word w=score(h,Traits(h));
            if (t==8) {
                for (int i=0;i<8;i++) fprintf(stdout,"%u%c",unsigned(h.block[i]),(i==7?'\n':' '));
                continue;
            }
            int top=t==0 ? N : sizeOf(h.block[t-1]);
            auto extend=[&](auto &&rec,int chosen,int possible,int size)->void {
                if (size>=3) {
                    ++legal;
                    stat[t+1][78-h.saving-(size*(size-1)/2-1)].expected+=w;
                    if (admissible(h,chosen,size)) {
                        ++tried;
                        h.add(chosen);
                        following.insert(Canon(h).best);
                        h.undo();
                    }
                }
                if (size==top) return;
                while (possible) {
                    int i=first(possible);
                    possible&=possible-1;
                    rec(rec,chosen|bit(i),possible&~h.neighbours[i],size+1);
                }
            };
            extend(extend,0,All,0);
        }

        if (t<8) {
            cerr<<"AUGMENT "<<t<<" "<<legal<<" admissible "<<tried
                <<" children "<<following.size()<<endl;
            level.assign(following.begin(),following.end());
        }
    }
    ensure(level.size()==1165667 && fflush(stdout)==0);
}
// Does the marked last block have maximum invariant among the minimum
// size blocks? The primary comparison of degrees has already passed.
// Compare marks by signature and, in case of ties, the full marked form.
// The mark is preserved in the canonical form as the last k points.
bool bestMark(const Family &h,int weight,const Traits &val) {
    int b=h.block[h.t-1], k=sizeOf(b);
    Word v=val.signature(b);
    Blocks self;
    bool ready=false;
    for (int i=h.t-2;i>=0 && sizeOf(h.block[i])==k;i--) {
        int a=h.block[i];
        if (strength(h,a,0)!=weight) continue;
        Word u=val.signature(a);
        if (u>v) return false;
        if (u==v) {
            if (!ready) { self=Canon(h,b).best;ready=true; }
            if (self<Canon(h,a).best) return false;
        }
    }
    return true;
}

// If a permutation fixes the old family and moves the proposed new
// block, it sends at least one of its points to another point with
// the same old signature. Reduce twins directly. Otherwise compare
// the full marked canonical forms, but only between potential copies.
struct Siblings {
    bool computed=false;
    int related[N],twins[N];
    Word value[N];
    vector<tuple<Word,Blocks>> shown;
    void initialize(const Family &h) {
        Traits f(h);
        int incident[N]{};
        for (int e=0;e<h.t;e++) for (int q=h.block[e];q;q&=q-1)
            incident[first(q)]|=bit(e);
        for (int i=0;i<N;i++) {
            related[i]=twins[i]=0;
            value[i]=f.value[i];
            for (int j=0;j<N;j++) if (f.value[i]==f.value[j]) {
                if (incident[i]==incident[j]) {
                    if (j<i) twins[i]|=bit(j);
                } else related[i]|=bit(j);
            }
        }
        computed=true;
    }
    bool fresh(Family &h,int b) {
        if (!computed) initialize(h);
        int may=0;
        Word s=0;
        for (int q=b;q;q&=q-1) {
            int i=first(q);
            if (twins[i]&~b) return false;
            may|=related[i];
            s+=value[i];
        }
        if (!(may&~b)) return true;
        h.add(b);
        Blocks rep=Canon(h,b).best;
        h.undo();
        for (const auto &p:shown) if (get<0>(p)==s && get<1>(p)==rep) return false;
        shown.emplace_back(s,rep);
        return true;
    }
};

Word examined=0;
void extend(Family &h,Word mass) {
    int t=h.t;
    if (t==Max) return;
    int cap[N]{}, global=0, w[N];
    for (int i=0;i<N;i++) w[i]=1<<(4*h.count[i]);
    for (int e=t-1;e>=0 && sizeOf(h.block[e])==3;e--) {
        int b=h.block[e], s=strength(h,b,0);
        global=max(global,s);
        for (int u=b;u;u&=u-1) {
            int i=first(u);
            cap[i]=max(cap[i],s+15*w[i]);
        }
    }
    Siblings orbit;
    auto visit=[&](int b,int weight,bool tied){
        if (mass!=factorial && !orbit.fresh(h,b)) return;
        h.add(b);
        Traits r(h);
        if (!tied || bestMark(h,weight,r)) {
            Word w=score(h,r);
            if (++examined%10000000==0) cerr<<examined<<" certificates checked"<<endl;
            extend(h,w);
        }
        h.undo();
    };
    int ways=0;
    for (int i=0;i<N-2;i++) {
        int possible=All&~h.neighbours[i]&(~0u<<(i+1));
        while (possible) {
            int j=first(possible);
            possible&=possible-1;
            for (int q=possible&~h.neighbours[j];q;q&=q-1) {
                int k=first(q);
                ++ways;
                int weight=16*(w[i]+w[j]+w[k]);
                int prior=max(max(global,cap[i]),max(cap[j],cap[k]));
                if (weight>=prior)
                    visit(bit(i)|bit(j)|bit(k),weight,weight==prior);
            }
        }
    }
    if (ways) stat[t+1][76-h.saving].expected+=ways*mass;
    int largest=sizeOf(h.block[t-1]);
    if (largest>3) {
        // This case occurs only in the early layers.
        auto larger=[&](auto &&rec,int b,int available,int k)->void {
            if (k>=4) {
                stat[t+1][78-h.saving-(k*(k-1)/2-1)].expected+=mass;
                if (admissible(h,b,k)) visit(b,strength(h,b,1),true);
            }
            if (k==largest) return;
            while (available) {
                int i=first(available);available&=available-1;
                rec(rec,b|bit(i),available&~h.neighbours[i],k+1);
            }
        };
        larger(larger,0,All,0);
    }
}

}
int main(int argc,char **argv){
    using namespace efl;
    ios::sync_with_stdio(false);cin.tie(nullptr);
    initialize();
    if (argc==2 && string(argv[1])=="start") {
        sparse();
        report(cerr,0,8);
        return 0;
    }
    ensure(argc==4 && string(argv[1])=="extend");
    int shard=stoi(argv[2]),parts=stoi(argv[3]);
    ensure(0<=shard && shard<parts && parts<=100000);
    int index=0, seeds=0;
    char line[96];
    while (fgets(line,sizeof line,stdin)) {
        if (index++%parts!=shard) continue;
        Family h;
        const char *p=line;
        for (int i=0;i<8;i++) {
            int f=0;
            while (*p>='0' && *p<='9') { f=10*f+*p-'0';++p;ensure(f<=All); }
            ensure(*p++==(i==7?'\n':' '));
            h.add(f);
        }
        ensure(!*p);
        for (int i=1;i<8;i++) ensure(sizeOf(h.block[i-1])>=sizeOf(h.block[i]));
        ++seeds;
        extend(h,labeled(h,Traits(h)));
        if (seeds%100000==0) cerr<<seeds<<" roots processed\n";
    }
    ensure(feof(stdin) && !ferror(stdin) && index==1165667);
    cout<<"SETTINGS "<<shard<<" "<<parts<<" "<<seeds<<endl;
    report(cout,9,Max);
    return cout.good()?0:1;
}
