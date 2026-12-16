// Check the individual gate lists without assuming the generator is correct.
// Read one or more witness files. Write all successful representative masks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
using namespace std;
using Word = uint64_t;
constexpr int r=7, pins=16+r;
constexpr Word all=~Word(0);
Word variable[r][2];
long long assignments=0, consistent=0;
int histogram[36]{};
set<Word> good;

void require(bool ok,const string &why) {
    if (!ok) throw runtime_error(why);
}
bool adjacent(int x,int y) {
    int gap=abs(x-y);
    return 2<=gap && gap<=6;
}

struct Test {
    Word d;
    int z,n;
    struct Gate { int op,a,b; };
    Gate g[35];
    int x[r],y[r];

    explicit Test(const string &line) {
        istringstream s(line);
        require(bool(s>>hex>>d>>dec>>z>>n),"header");
        require(z>=0 && z<128 && 1<=n && n<=35,"size or orientation");
        int t=0;
        for (int k=0;k<64;k++) if (d>>k&1) {
            require(t<r && adjacent(k/8,k%8),"invalid exception");
            x[t]=k/8;
            y[t++]=k%8;
        }
        require(t==r,"number of exceptions");
        for (int i=0;i<n;i++) {
            auto &[op,a,b]=g[i];
            require(bool(s>>op>>a>>b),"missing gate");
            require((op==0 || op==1) && 0<=a && a<pins+i && 0<=b && b<pins+i,
                    "invalid opcode or wire");
        }
        s>>ws;
        require(s.eof(),"trailing input");
    }

    void check() const {
        Word wires[pins+35];
        // -1 means that this fibre contains no selected pin on that shore.
        for (int row=-1;row<8;row++) for (int col=-1;col<8;col++) {
            for (int i=0;i<8;i++) {
                wires[i]   = row==i ? all : 0;
                wires[8+i] = col==i ? all : 0;
            }
            bool ordinary=row>=0 && col>=0 && adjacent(row,col)
                         && !(d>>(8*row+col)&1);
            for (int half=0;half<2;half++) {
                Word allowed=all, want=ordinary ? all : 0;
                for (int i=0;i<r;i++) {
                    Word partner=variable[i][half];
                    wires[16+i]=partner;
                    // At a column anchor the partner is a row pin from group x.
                    // At a row anchor the partner is a column pin from group y.
                    if (z>>i&1) {
                        if (col==y[i]) want|=partner;
                        if (row>=0 && row!=x[i]) allowed&=~partner;
                    } else {
                        if (row==x[i]) want|=partner;
                        if (col>=0 && col!=y[i]) allowed&=~partner;
                    }
                }
                for (int i=0;i<n;i++) {
                    auto [op,a,b]=g[i];
                    wires[pins+i]=op ? wires[a]&wires[b] : wires[a]|wires[b];
                }
                assignments+=64;
                consistent+=__builtin_popcountll(allowed);
                if ((wires[pins+n-1]^want)&allowed)
                    throw runtime_error("gate mismatch at "+to_string(row)+","+to_string(col));
            }
        }
    }

    Word representative() const {
        Word best=d;
        for (int swap=0;swap<2;swap++) for (int sign:{1,-1}) for (int k=0;k<8;k++) {
            Word v=0;
            for (int i=0;i<r;i++) {
                int a=(8+k+sign*(swap ? y[i] : x[i]))%8;
                int b=(8+k+sign*(swap ? x[i] : y[i]))%8;
                v|=Word(1)<<(8*a+b);
            }
            best=min(best,v);
        }
        return best;
    }
};

int main(int argc,char **argv) {
    if (argc<2) return 1;
    for (int i=0;i<r;i++) for (int v=0;v<128;v++)
        if (v>>i&1) variable[i][v/64]|=Word(1)<<(v%64);
    long lines=0;
    for (int file=1;file<argc;file++) {
        ifstream in(argv[file]);
        require(bool(in),"cannot read witness file");
        string line;
        while (getline(in,line)) {
            ++lines;
            try {
                Test t(line);
                t.check();
                histogram[t.n]++;
                good.insert(t.representative());
            } catch (const exception &e) {
                cerr<<"witness "<<lines<<" failed: "<<e.what()<<'\n';
                return 2;
            }
        }
        require(in.eof(),"read failed");
    }
    cerr<<lines<<" gate lists and "<<good.size()<<" orbits\n";
    cerr<<assignments<<" table entries, "<<consistent<<" satisfying the local restrictions\n";
    for (int i=0;i<=35;i++) if (histogram[i])
        cerr<<i<<" gates: "<<histogram[i]<<'\n';
    for (Word d:good) cout<<hex<<d<<'\n';
    return cout.good() ? 0 : 3;
}
