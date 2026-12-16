// Additional checks. Include exactly the generator compiled for the replay.
#define main census_entry
#include "design.cpp"
#undef main

namespace {
using namespace efl;

Word fact(int n) {
    Word w=1;
    for(int i=2;i<=n;i++) w*=i;
    return w;
}

void defects() {
    Lab a=bank[0].lab, z=a;
    Mask paint[Max]{};
    Family h;
    ensure(proper(h,a,paint));
    z[1]=0;
    ensure(!proper(h,z,paint));
    z[1]=N;
    ensure(!proper(h,z,paint));
    h.add(7);
    paint[0]=bit(2);
    ensure(proper(h,a,paint));
    ensure(Canon(h).aut==fact(3)*fact(10));
    for (int bad:{0,1,3,7,11,All+1}) {
        bool refused=false;
        try { h.add(bad); } catch (const runtime_error &) { refused=true; }
        ensure(refused && h.t==1);
    }
    for (int bad:{0,bit(1),bit(1)|bit(2),bit(13)}) {
        paint[0]=bad;
        ensure(!proper(h,a,paint));
    }
    paint[0]=bit(2);
    int b=1+bit(3)+bit(6);
    h.add(b);
    paint[1]=bit(6);
    ensure(proper(h,a,paint));
    ensure(Canon(h).aut==8*fact(8));
    ensure(Canon(h,7).best==Canon(h,b).best);
    ensure(Canon(h,b).aut==4*fact(8));
    paint[1]=paint[0];
    ensure(!proper(h,a,paint));
    paint[1]=bit(6);
    h.block[1]=11;
    ensure(!proper(h,a,paint));
    h.block[1]=b;
    h.undo();
    h.saving++;
    ensure(!proper(h,a,paint));

    // Rotation must omit exactly the colors of the uncovered pairs.
    for (int trial:{0,1,127,255}) {
        const Trial &p=bank[trial];
        for(int i=0;i<N;i++) for(int adj=0;adj<=All;adj++) if (!(adj&bit(i))) {
            int avail=All;
            for(int j=0;j<N;j++) if(i!=j && !(adj&bit(j)))
                avail^=bit((p.lab[i]+p.lab[j])%N);
            ensure(avail==p.unused(i,adj));
        }
    }
    cout<<"Malformed witnesses rejected. Marked symmetry and palette checks passed.\n";
}

// Enumerate *labeled* designs by assigning the first uncovered pair
// to one block, including size two. No canonical pruning in this tree.
struct Small {
    int n;
    Word labeledCount=0;
    Vector free{};
    Family h;
    map<Blocks,Word> counts,weights;
    explicit Small(int a):n(a) {
        for (int i=0;i<n;i++) free[i]=(bit(n)-1)^bit(i);
        visit();
        for (const auto &[rep,num]:counts) ensure(weights.at(rep)==num);
    }
    void visit() {
        int i=0;
        while(i<n && !free[i]) ++i;
        if (i==n) {
            ++labeledCount;
            auto form=Canon(h);
            if (!counts[form.best]++) {
                int supportSize=0;
                for (int k=0;k<n;k++) if(h.count[k]) ++supportSize;
                // Move from 13 points to n by removing the extra isolates.
                ensure(form.aut==groupSize(h,Traits(h)));
                Word core=form.aut/fact(13-supportSize);
                ensure(core && core*fact(13-supportSize)==form.aut);
                Word aut=core*fact(n-supportSize);
                ensure(fact(n)%aut==0);
                weights[form.best]=fact(n)/aut;
                ensure(certify(h)>0);
            }
            return;
        }
        int j=first(free[i]), others=free[i]&free[j];
        for (int s=others;;s=(s-1)&others) {
            int b=s|bit(i)|bit(j);
            bool ok=true;
            for (int q=s;q;q&=q-1) {
                int k=first(q);
                if ((free[k]&b)!=(b^bit(k))) ok=false;
            }
            if (ok) {
                for (int q=b;q;q&=q-1) free[first(q)]^=b^(q&-q);
                if (s) h.add(b);
                visit();
                if (s) h.undo();
                for (int q=b;q;q&=q-1) free[first(q)]|=b^(q&-q);
            }
            if (!s) break;
        }
    }
};
}
int main() {
    efl::initialize();
    defects();
    const int iso[]={0,1,1,2,3,5,10,24,69};
    const int num[]={0,1,1,2,6,32,353,8390,433039};
    for(int n=1;n<=8;n++) {
        Small v(n);
        efl::ensure(int(v.counts.size())==iso[n] && int(v.labeledCount)==num[n]);
        cout<<n<<" points "<<v.counts.size()<<" orbits "<<v.labeledCount<<" labeled\n";
    }
    return cout.good()?0:1;
}
