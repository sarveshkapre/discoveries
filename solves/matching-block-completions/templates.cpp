// Generates witnesses. The separate verifier needs no fact about this search.
// Three mixed cuts are adapted from the November 27 discussion by JunhongLimQ.
// Label y_j here stands for the original column group j-2, taken modulo 8.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using Mask = uint64_t;
constexpr int n = 7;
constexpr int pins = 16+n;
Mask board;
int first(Mask x) { return __builtin_ctzll(x); }
int sizeOf(Mask x) { return __builtin_popcountll(x); }
Mask bit(int x) { return Mask(1)<<x; }

struct Pattern {
    int side[6]{}, containing[8]{};
    void prepare(int r) {
        // 123 | 567, 345 | 701, 04 | 26
        int colors[] = {14,224,56,131,17,68};
        for (int i=0;i<6;i++) {
            int a = colors[i];
            side[i] = 257*(((a<<r)|(a>>(8-r)))&255);
            for (int j=0;j<8;j++)
                if ((side[i]>>j)&1) containing[j] |= 1<<i;
        }
    }
} patterns[4];

struct Recipe {
    int owner[n], side[6], coupled;
    int source[6]{}, target[6]{}, reuse[6]{};
    Mask rest;
};

// A heuristic. Cost includes the OR that would join this fibre to the others.
bool propose(Mask d, const Pattern &base, int orientation,
             const int *x, const int *y, Recipe &h) {
    int left[6], active=0;
    copy(base.side, base.side+6, left);
    for (int i=0;i<n;i++) {
        int p = (orientation>>i&1) ? y[i] : x[i];
        int q = p==x[i] ? y[i] : x[i];
        h.owner[i]=p;
        int f=base.containing[q&7];
        int opposite=((f>>1)&21)|((f<<1)&42);
        for (int s=base.containing[p&7]&opposite;s;s&=s-1)
            left[first(s)] &= ~(1<<p);
        active |= 1<<p;
    }
    int cost=n+sizeOf(active), seen=0;
    Mask rem=board^d;
    for (int j=0;j<6;j+=2) {
        int l=left[j], r=left[j+1];
        if (!(r&255)) l&=255;
        if (!(l>>8)) r&=0xff00;
        if (!(l&255)) r&=255;
        if (!(r>>8)) l&=0xff00;
        h.side[j]=l;
        h.side[j+1]=r;
        cost+=sizeOf(l)+sizeOf(r);
        int both=(l&(l>>8))|(r&(r>>8));
        cost-=sizeOf(both&seen);
        seen|=both;
        for (int p=l&255;p;p&=p-1) rem&=~(Mask(r>>8)<<(8*first(p)));
        for (int p=r&255;p;p&=p-1) rem&=~(Mask(l>>8)<<(8*first(p)));
    }
    int coupled=active&(active>>8)&seen;
    cost+=sizeOf(rem);
    if (cost>36+sizeOf(coupled)+sizeOf(rem)/2) return false;
    fill(h.reuse,h.reuse+6,0);
    if (cost-sizeOf(coupled)>36) {
        // Reuse one two-color signal per side, paying for uncovered pairs once.
        for (int j=0;j<6;j++) {
            int lost=(base.side[j^1]&~h.side[j^1])&active;
            if (!lost) continue;
            int colors=(h.side[j]|(h.side[j]>>8))&255;
            Mask best=0;
            for (int f=colors;f;f&=f-1) for (int g=f&(f-1);g;g&=g-1) {
                int p=first(f), q=first(g), use=0;
                Mask covered=0;
                for (int m=lost;m;m&=m-1) {
                    int w=first(m);
                    if (w%8==p || w%8==q) continue;
                    int need=((1<<p)|(1<<q))<<(w<8 ? 8 : 0);
                    if ((h.side[j]&need)!=need) continue;
                    Mask e=w<8 ? (bit(p)|bit(q))<<(8*w)
                               : (bit(p*8)|bit(q*8))<<(w-8);
                    if ((e&rem)==e) {
                        covered|=e;
                        use|=1<<w;
                    }
                }
                if (sizeOf(covered)>sizeOf(best)) {
                    best=covered;
                    h.source[j]=p;
                    h.target[j]=q;
                    h.reuse[j]=use;
                }
            }
            rem^=best;
            cost-=sizeOf(best)/2;
            coupled&=~(h.reuse[j]|(h.reuse[j]>>8));
            if (cost<=36) break;
        }
    }
    h.coupled=coupled;
    h.rest=rem;
    return cost-sizeOf(coupled)<=36;
}

struct Net {
    vector<array<int,3>> nodes;
    int gate(int op,int a,int b) {
        int next=pins+int(nodes.size());
        nodes.push_back({op,a,b});
        return next;
    }
    int either(int a,int b) {
        if (a<0) return b;
        if (b<0) return a;
        return gate(0,a,b);
    }
    void emit(Mask d,int orientation,const Recipe &h) {
        int answer=-1, mixed[8], star[16];
        fill(mixed,mixed+8,-1);
        fill(star,star+16,-1);
        for (int e=0;e<n;e++) {
            int i=h.owner[e];
            star[i]=either(star[i],16+e);
        }
        for (Mask m=h.rest;m;m&=m-1) {
            int i=first(m)/8, j=8+first(m)%8;
            if (star[i]<0) swap(i,j);
            assert(star[i]>=0);
            star[i]=either(star[i],j);
        }
        auto group=[&](int j) {
            int colors[8], out=-1;
            for (int i=0;i<8;i++) {
                int a=(h.side[j]>>i)&257;
                if (a==257) {
                    if (mixed[i]<0) mixed[i]=either(i,8+i);
                    colors[i]=mixed[i];
                } else colors[i]=a==1 ? i : a==256 ? i+8 : -1;
            }
            if (h.reuse[j]) {
                int u=h.source[j],v=h.target[j];
                out=either(colors[u],colors[v]);
                colors[u]=colors[v]=-1;
                for (int t=h.reuse[j];t;t&=t-1) {
                    int w=first(t);
                    star[w]=either(star[w],out);
                }
            }
            for (int wire:colors) out=either(out,wire);
            return out;
        };
        for (int j=0;j<6;j+=2) if (h.side[j]) {
            int x=group(j), y=group(j+1);
            answer=either(answer,gate(1,x,y));
        }
        for (int i=0;i<8;i++) if (h.coupled>>i&1) {
            int target=either(star[i],star[8+i]);
            answer=either(answer,gate(1,mixed[i],target));
            star[i]=star[8+i]=-1;
        }
        for (int i=0;i<16;i++) if (star[i]>=0)
            answer=either(answer,gate(1,i,star[i]));
        assert(answer==int(nodes.size())+pins-1 && nodes.size()<=35);
        cout<<hex<<d<<dec<<" "<<orientation<<" "<<nodes.size();
        for (auto g:nodes) cout<<" "<<g[0]<<" "<<g[1]<<" "<<g[2];
        cout<<"\n";
    }
};

Mask change(Mask d,int t) {
    Mask y=0;
    while (d) {
        int k=first(d);d&=d-1;
        int i=k/8,j=k%8;
        if (t&16) swap(i,j);
        if (t&8) {i=8-i;j=8-j;}
        y|=bit(((i+t)&7)*8+((j+t)&7));
    }
    return y;
}
long reps=0, sent=0;
void visit(Mask d,Mask rem,int count) {
    if (count) {
        for (;sizeOf(rem)>=count;rem&=rem-1)
            visit(d|(rem&-rem),rem&(rem-1),count-1);
        return;
    }
    for (int t=1;t<32;t++) if (change(d,t)<d) return;
    ++reps;
    int x[n],y[n],q=0;
    for (Mask s=d;s;s&=s-1) {
        int v=first(s);
        x[q]=v/8;
        y[q]=8+v%8;
        ++q;
    }
    Recipe plan;
    for (const auto &p:patterns) for (int z=0;z<(1<<n);z++) {
        if (propose(d,p,z,x,y,plan)) {
            Net{}.emit(d,z,plan);
            ++sent;
            return;
        }
    }
}
int main() {
    ios::sync_with_stdio(false);
    for (int i=0;i<8;i++) for (int j=2;j<=6;j++) board|=bit(8*i+(i+j)%8);
    for (int i=0;i<4;i++) patterns[i].prepare(i);
    visit(0,board,n);
    cerr<<sent<<" witnesses from "<<reps<<" representatives\n";
    return cout.good() ? 0 : 1;
}
