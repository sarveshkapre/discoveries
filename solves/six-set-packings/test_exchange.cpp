// Test the exchange search on synthetic owner sets by exhaustive subset selection.
// All high bits are real indices among 99 incumbents. The actual family is
// used only to initialize the search and validate the coordinate permutations.
#define EXCHANGE_LIBRARY
#include "extend.cpp"
#include <random>
#include <sstream>
static bool direct(const vector<Candidate>& items, int k,int g) {
    for(unsigned bits=0;bits<(1u<<items.size());++bits) {
        if(std::popcount(bits)!=k+g)continue;
        bool possible=true;
        M owners=0;
        for(unsigned i=0;i<items.size() && possible;++i)if(bits>>i&1) {
            owners|=items[i].mask;
            for(unsigned j=0;j<i;++j)if((bits>>j&1)&&!ok(items[i].word,items[j].word))possible=false;
        }
        if(possible && card(owners)<=k)return true;
    }
    return false;
}
int main(int argc,char**argv) {
    if(argc!=3)return 2;
    Search S(10,argv[1],argv[2]);
    Perm id; for(unsigned i=0;i<58;++i)id[i]=i;
    S.aut={id};
    unsigned yes=0,no=0;
    std::mt19937 gen(585999);
    int width[16]={0,1,2,5,33,54,60,63,64,65,70,76,93,94,97,98};
    for(int trial=0;trial<1200;++trial) {
        const int k=1+trial%10, g=(trial/10)%2, n=14;
        vector<Candidate> data;
        int planted=trial%3==0 ? k+g : 0;
        S.K=k; S.by.assign(k+1,{});
        while(int(data.size())<n) {
            int i=data.size();W w=0;M mask=0;
            if(i<planted) {
                w=1u | (W(31)<<(1+5*i));
                for(int j=0;j<k;++j)if(gen()%3)mask|=M(1)<<width[15-j];
            } else {
                while(std::popcount(w)<6)w|=W(1)<<(gen()%58);
                int count=1+(gen()%k);
                while(card(mask)<count)mask|=M(1)<<width[gen()%16];
            }
            if(!mask) mask=M(1)<<98;
            if(std::any_of(data.begin(),data.end(),[=](auto x){return x.word==w;}))continue;
            data.push_back({mask,w});
            S.by[card(mask)].push_back(data.back());
        }
        bool expected=direct(data,k,g);
        if(planted && !expected)throw std::logic_error("missed planted family");
        std::ostringstream quiet;
        auto *buf=std::cout.rdbuf(quiet.rdbuf());
        bool actual=false;
        for(int r=0;r<=k;++r) if(!S.by[r].empty() && S.audit(r,g)) {actual=true;break;}
        std::cout.rdbuf(buf);
        if(actual!=expected)throw std::logic_error("regression mismatch");
        if(actual)++yes;else ++no;
    }
    std::cout<<"1200 synthetic cases: "<<yes<<" positive, "<<no<<" negative, all agree\n";
    return !(yes && no);
}
