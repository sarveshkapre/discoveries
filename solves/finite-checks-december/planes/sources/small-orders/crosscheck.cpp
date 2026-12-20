// Independent frame enumeration. CLI takes the hard residual cases emitted by bound.cpp for the specified order and ceiling.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Host=vector<Mask>;
using Case=pair<int,Host>;
using Bits=array<uint64_t,13>;

bool gate(int wiring,int data){
    int live=0,read=0;
    for(int i=0;i<3;++i){
        bool arm[2];
        for(int side=0;side<2;++side){
            arm[side]=data&(1<<(2*i+side));
            for(int prev=0;prev<i;++prev,++read)
                arm[side]|=((wiring>>read)&1) && ((live>>prev)&1);
        }
        if(arm[0] && arm[1])live|=1<<i;
    }
    return (live&(wiring>>6))!=0;
}
Host model(int wiring){
    vector<int> labels;
    set<uint64_t> seen;
    for(int p=0;p<64;++p)if(!gate(wiring,p)){
        uint64_t sig=0;
        for(int l=0;l<64;++l)if(!gate(wiring,l)&&gate(wiring,p|l))sig|=uint64_t(1)<<l;
        if(sig && seen.insert(sig).second)labels.push_back(p);
    }
    Host rows;
    for(int p:labels){
        Mask row=0;
        for(unsigned j=0;j<labels.size();++j)if(gate(wiring,p|labels[j]))row|=Mask(1)<<j;
        rows.push_back(row);
    }
    return rows;
}
struct Edge{int r,c; bool pointCenter;};
struct Check{
    int degree=9, ceiling=78;
    map<Case,long long> remaining;
    long long all=0,nontrivial=0;
    vector<Edge> edges;
    vector<Bits> compatible;
    Host h;
    void walk(Bits candidates,int size, Mask points,Mask lines,Mask pointLeaves,Mask lineLeaves){
        ++all;
        int cross=0,k=0,cells=0;Mask blocked=0,columns=0;
        for(unsigned i=0;i<h.size();++i){
            if((pointLeaves>>i)&1)blocked|=h[i];
            if((points>>i)&1)cross+=popcount(h[i]&lines);
        }
        array<Mask,27> live{};
        for(Mask row:h)if(!(row&lineLeaves) && (row&~blocked)){
            Mask visible=row&~blocked;live[k++]=visible;columns|=visible;cells+=popcount(visible);
        }
        int cols=popcount(columns),budget=ceiling-degree*size+cross;
        if(min(3*min(cells,k+cols),2*cells+min(k,cols))>budget){
            Host pattern;
            for(int i=0;i<k;++i){
                Mask packed=0,m=columns;
                for(int j=0;m;++j,m&=m-1)if(live[i]&(m&-m))packed|=Mask(1)<<j;
                pattern.push_back(packed);
            }
            sort(pattern.begin(),pattern.end());
            auto it=remaining.find({budget,pattern});
            if(it==remaining.end() || it->second==0)throw logic_error("uncovered residual frame");
            --it->second;++nontrivial;
        }
        for(unsigned word=0;word<(edges.size()+63)/64;++word)while(candidates[word]){
            int e=64*word+countr_zero(candidates[word]);candidates[word]&=candidates[word]-1;
            if(size==10)throw logic_error("eleven compatible pairs");
            Bits next{};
            for(unsigned j=word;j<(edges.size()+63)/64;++j)next[j]=candidates[j]&compatible[e][j];
            auto [r,c,pc]=edges[e];Mask rb=Mask(1)<<r,cb=Mask(1)<<c;
            walk(next,size+1,points|(pc?rb:0),lines|(pc?0:cb),
                 pointLeaves|(pc?0:rb),lineLeaves|(pc?cb:0));
        }
    }
    void run(const Host& rows){
        h=rows;edges.clear();
        for(int c=int(h.size())-1;c>=0;--c)for(int r=int(h.size())-1;r>=0;--r)if((h[r]>>c)&1)
            for(bool pc:{false,true})edges.push_back({r,c,pc});
        if(edges.size()>64*Bits{}.size())throw logic_error("candidate mask too small");
        compatible.assign(edges.size(),Bits{});
        Bits active{};
        for(unsigned i=0;i<edges.size();++i){
            active[i/64]|=uint64_t(1)<<(i%64);
            auto a=edges[i];
            for(unsigned j=i+1;j<edges.size();++j){
                auto b=edges[j];
                if(a.r==b.r || a.c==b.c)continue;
                if(((h[a.r]>>b.c)&1) && !(a.pointCenter && !b.pointCenter))continue;
                if(((h[b.r]>>a.c)&1) && !(b.pointCenter && !a.pointCenter))continue;
                compatible[i][j/64]|=uint64_t(1)<<(j%64);
            }
        }
        walk(active,0,0,0,0,0);
    }
};
int main(int argc,char** argv){
    if(argc!=2 && argc!=4)return 2;
    Check check;
    if(argc==4){
        const int q=stoi(argv[2]);check.ceiling=stoi(argv[3]);
        if(q<4 || q>16 || check.ceiling<0 || check.ceiling>1000)return 2;
        check.degree=q+1;
    }
    ifstream f(argv[1]);if(!f)return 2;
    string line;
    while(getline(f,line)){
        istringstream in(line);int budget;long long count;Mask row;Host h;
        if(!(in>>budget>>count) || count<1)return 2;
        while(in>>row)h.push_back(row);
        if(!in.eof())return 2;
        if(h.empty()||!check.remaining.emplace(make_pair(budget,h),count).second)return 2;
    }
    set<Host> hosts;
    for(int w=64;w<512;++w)hosts.insert(model(w));
    for(auto& h:hosts)check.run(h);
    for(const auto& [key,count]:check.remaining)if(count)throw logic_error("excess residual frames");
    cout<<"Independent clique census: "<<hosts.size()<<" hosts, "<<check.all<<" frames, "
        <<check.nontrivial<<" nontrivial frames across "<<check.remaining.size()<<" exact residual cases.\n";
    return hosts.size()==15 && check.all==39917148?0:2;
}
