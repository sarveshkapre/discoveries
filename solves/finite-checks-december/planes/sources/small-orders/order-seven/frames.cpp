// Write the exact multiset of residual matrices with both bounds on repeated types.
// The two modes use independently implemented truth tables and frame traversals.
#define main old_clique_cli
#include "../crosscheck.cpp"
#undef main
#define main old_host_cli
#include "../../verify_three.cpp"
#undef main

using Record = tuple<int,int,int,Host>;
struct Inventory {
    int degree, ceiling;
    map<Record,long long> counts;
    long long visits=0, hard=0;
    void save(int budget, int freeRows, int freeCols, Host rows, Mask columns) {
        for(Mask& row:rows) {
            Mask packed=0, rest=columns;
            for(int j=0;rest;++j,rest&=rest-1)
                if(row&(rest&-rest))packed|=Mask(1)<<j;
            row=packed;
        }
        sort(rows.begin(),rows.end());
        ++counts[{budget,freeRows,freeCols,rows}];
        ++hard;
    }
};

// Extend a matching in increasing row order; the sole allowed cross edge is center to center.
void rowsWalk(Inventory& inv,const Host& h,int first,int t,Mask points,Mask lines,
              Mask pointLeaves,Mask lineLeaves,Mask forbidden,int crossings) {
    ++inv.visits;
    Mask visible=0, meetsPoint=0;
    int a=0,m=0,freeRows=0;
    for(unsigned i=0;i<h.size();++i) {
        if(points&(Mask(1)<<i))meetsPoint|=h[i];
        if(h[i]&lineLeaves)continue;
        Mask row=h[i]&~forbidden;
        if(row){++a;m+=popcount(row);visible|=row;freeRows+=!(h[i]&lines);}
    }
    int b=popcount(visible), budget=inv.ceiling-inv.degree*t+crossings;
    if(min(3*min(m,a+b),2*m+min(a,b))>budget) {
        Host residual;
        for(Mask row:h)if(!(row&lineLeaves) && (row&visible))residual.push_back(row&visible);
        inv.save(budget,freeRows,popcount(visible&~meetsPoint),residual,visible);
    }
    if(!m)return;
    for(int i=first;i<int(h.size());++i) {
        Mask row=h[i], point=Mask(1)<<i;
        if(row&lineLeaves)continue;
        for(Mask x=row&~(forbidden|lines|lineLeaves);x;x&=x-1) {
            Mask line=x&-x;
            if(t>=10 && (!(line&meetsPoint) || !(row&lines)))throw logic_error("eleventh pair");
            if(!(line&meetsPoint))
                rowsWalk(inv,h,i+1,t+1,points|point,lines,pointLeaves,lineLeaves|line,
                         forbidden,crossings+popcount(row&lines));
            if(!(row&lines))
                rowsWalk(inv,h,i+1,t+1,points,lines|line,pointLeaves|point,lineLeaves,
                         forbidden|row,crossings+popcount(h[countr_zero(line)]&points));
        }
    }
}

struct Cliques {
    Inventory& inv;
    Host h;
    vector<Edge> edges;
    vector<Bits> after;

    void walk(Bits left,vector<Edge>& chosen) {
        ++inv.visits;
        Mask allowedRows=(Mask(1)<<h.size())-1, allowedCols=allowedRows;
        Mask rowCenters=0,colCenters=0, freeR=allowedRows,freeC=allowedCols;
        for(Edge e:chosen) {
            if(e.pointCenter){
                rowCenters|=Mask(1)<<e.r;
                allowedRows&=~h[e.c];freeC&=~h[e.r];
            } else {
                colCenters|=Mask(1)<<e.c;
                allowedCols&=~h[e.r];freeR&=~h[e.c];
            }
        }
        Mask allCols=0,allRows=0;int m=0,cross=0;
        for(Mask x=allowedRows;x;x&=x-1) {
            Mask row=h[countr_zero(x)]&allowedCols;
            if(row){allRows|=x&-x;allCols|=row;m+=popcount(row);}
        }
        for(Mask r=rowCenters;r;r&=r-1)cross+=popcount(h[countr_zero(r)]&colCenters);
        int a=popcount(allRows),b=popcount(allCols);
        int budget=inv.ceiling-inv.degree*int(chosen.size())+cross;
        if(min({3*m,3*(a+b),2*m+min(a,b)})>budget) {
            Host residual;
            for(Mask r=allRows;r;r&=r-1)residual.push_back(h[countr_zero(r)]&allCols);
            inv.save(budget,popcount(allRows&freeR),popcount(allCols&freeC),residual,allCols);
        }
        const unsigned words=(edges.size()+63)/64;
        for(unsigned w=0;w<words;++w)while(left[w]) {
            int index=64*w+countr_zero(left[w]);left[w]&=left[w]-1;
            if(chosen.size()>=10)throw logic_error("eleventh pair");
            Bits next{};
            for(unsigned j=w;j<words;++j)next[j]=left[j]&after[index][j];
            chosen.push_back(edges[index]);walk(next,chosen);chosen.pop_back();
        }
    }
    void run() {
        for(int c=int(h.size())-1;c>=0;--c)for(int r=int(h.size())-1;r>=0;--r)
            if(h[r]&(Mask(1)<<c))for(bool pc:{false,true})edges.push_back({r,c,pc});
        if(edges.size()>64*Bits{}.size())throw logic_error("bit mask too small");
        after.resize(edges.size());
        Bits all{};
        for(unsigned i=0;i<edges.size();++i) {
            all[i/64]|=uint64_t(1)<<(i%64);
            auto x=edges[i];
            for(unsigned j=i+1;j<edges.size();++j) {
                auto y=edges[j];if(x.r==y.r||x.c==y.c)continue;
                if((h[x.r]&(Mask(1)<<y.c)) && !(x.pointCenter && !y.pointCenter))continue;
                if((h[y.r]&(Mask(1)<<x.c)) && !(y.pointCenter && !x.pointCenter))continue;
                after[i][j/64]|=uint64_t(1)<<(j%64);
            }
        }
        vector<Edge> chosen; walk(all,chosen);
    }
};
int main(int argc,char** argv) {
    if(argc!=5)return 2;
    string mode=argv[1];int q=stoi(argv[2]),cap=stoi(argv[3]);
    if((mode!="rows"&&mode!="cliques")||q<4||q>7||cap<0||cap>1000)return 2;
    Inventory inv{q+1,cap,{}};
    set<Host> seen;
    for(int wiring=64;wiring<512;++wiring) {
        Host h;
        if(mode=="cliques")h=model(wiring);
        else {
            auto wide=build({0,0,wiring&1,(wiring>>1)&1,(wiring>>2)&3,(wiring>>4)&3},wiring>>6);
            h.assign(wide.begin(),wide.end());
        }
        if(!seen.insert(h).second)continue;
        if(mode=="rows")rowsWalk(inv,h,0,0,0,0,0,0,0,0);
        else {Cliques check{inv,h,{},{}};check.run();}
    }
    ofstream out(argv[4]);
    out<<q<<' '<<cap<<' '<<inv.visits<<' '<<inv.hard<<' '<<inv.counts.size()<<'\n';
    for(const auto& [key,n]:inv.counts){
        auto& [b,r,c,h]=key;out<<b<<' '<<r<<' '<<c<<' '<<n;
        for(Mask row:h)out<<' '<<row;
        out<<'\n';
    }
    out.close();
    cout<<mode<<": "<<seen.size()<<" hosts; "<<inv.visits<<" frames; "<<inv.hard
        <<" nontrivial frames; "<<inv.counts.size()<<" distinct records.\n";
    return out && seen.size()==15 && inv.visits==39917148?0:2;
}
