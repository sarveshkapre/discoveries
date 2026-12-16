// Constructive complete traversal of normalized four-unpaired exceptional sets.
// Every emitted record is an actual sequencing; bounded search failure is fatal.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using U64=uint64_t;
int P=47;
U64 ALL;
U64 rng=0x2f3d40a2c196e4bdULL;
U64 random64(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
U64 rotate(U64 x,int r){return r?((x>>r)|(x<<(P-r)))&ALL:x;}
int residue(int x){x%=P;return x<0?x+P:x;}
U64 nodes=0;
bool capped=false;
std::vector<unsigned char> order;
int shift=0;
bool dfs(U64 remaining,int current,U64 seen){
    if(++nodes>100000){capped=true;return false;}
    if(!(remaining&(remaining-1))){
        int last=__builtin_ctzll(remaining);
        if((current+last)%P!=1)return false;
        order.push_back(last);return true;
    }
    U64 available=remaining&~rotate(seen,current);
    U64 candidates=rotate(available,shift);
    while(candidates){
        int y=__builtin_ctzll(candidates);candidates&=candidates-1;
        int x=(y+shift)%P;
        int next=(current+x)%P;
        order.push_back(x);
        if(dfs(remaining^(U64(1)<<x),next,seen|(U64(1)<<next)))return true;
        order.pop_back();
        if(capped)return false;
    }
    return false;
}
struct Core{std::array<unsigned char,4> u;U64 mask;std::vector<int> free;};
bool prime(int p){if(p<2)return false;for(int d=2;d*d<=p;d++)if(p%d==0)return false;return true;}
void writebyte(unsigned char x){if(std::fwrite(&x,1,1,stdout)!=1){std::cerr<<"write failed\n";std::exit(3);}}
void writebytes(const void*x,size_t n){if(std::fwrite(x,1,n,stdout)!=n){std::cerr<<"write failed\n";std::exit(3);}}
int main(int argc,char**argv){
    if(argc>1)P=std::atoi(argv[1]);
    if(P<5||P>61||!prime(P)){std::cerr<<"prime must be between5 and61\n";return 2;}
    ALL=(U64(1)<<P)-1;
    std::setvbuf(stdout,nullptr,_IOFBF,1<<20);
    std::vector<Core> cores;
    for(int a=1;a<P;a++)for(int b=a+1;b<P;b++)for(int c=b+1;c<P;c++){
        int d=residue(1-a-b-c);if(d<=c)continue;
        Core core;core.u={(unsigned char)a,(unsigned char)b,(unsigned char)c,(unsigned char)d};
        U64 u=0,nu=0,b0=0;
        for(int x:core.u){u|=U64(1)<<x;nu|=U64(1)<<(P-x);b0|=U64(1)<<residue(1-x);b0|=U64(1)<<residue(x-1);}
        if((u&nu)||(b0&1)||(b0&(u|nu)))continue;
        core.mask=u|b0;
        for(int x=1;x<=P/2;x++)if(!((u|nu|b0)&((U64(1)<<x)|(U64(1)<<(P-x)))))core.free.push_back(x);
        cores.push_back(core);
    }
    writebytes("E475SEQ1",8);writebyte(P);writebyte(0);
    U64 cases=0,totalnodes=0,maxnodes=0,restarts=0;
    auto start=std::chrono::steady_clock::now();
    for(const Core&core:cores){
        writebytes(core.u.data(),4);
        U64 end=U64(1)<<core.free.size();
        for(U64 bits=0;bits<end;bits++){
            U64 mask=core.mask;
            for(size_t j=0;j<core.free.size();j++)if(bits>>j&1){int x=core.free[j];mask|=(U64(1)<<x)|(U64(1)<<(P-x));}
            U64 casenodes=0;bool solved=false;
            for(int attempt=0;attempt<200;attempt++){
                nodes=0;capped=false;shift=random64()%P;order.clear();
                solved=dfs(mask,0,3);
                casenodes+=nodes;
                if(solved)break;
                restarts++;
            }
            if(!solved){
                std::cerr<<"BOUNDED SEARCH FAILURE p="<<P<<" mask="<<mask<<" U=";
                for(int x:core.u)std::cerr<<x<<",";
                std::cerr<<" extension="<<bits<<"; this is not an UNSAT claim\n";return 2;
            }
            totalnodes+=casenodes;maxnodes=std::max(maxnodes,casenodes);
            writebyte(order.size());writebytes(order.data(),order.size());
            cases++;
            if(cases%2000000==0){
                double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
                std::cerr<<"generated "<<cases<<" sequences; "<<seconds<<" seconds\n";
            }
        }
    }
    writebytes("END475!\n",8);
    if(std::fflush(stdout)!=0){std::cerr<<"flush failed\n";return 3;}
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cerr<<"{\"prime\":"<<P<<",\"cores\":"<<cores.size()<<",\"verified_by_generator_cases\":"<<cases
             <<",\"search_nodes\":"<<totalnodes<<",\"max_case_nodes\":"<<maxnodes
             <<",\"bounded_restarts\":"<<restarts<<",\"seconds\":"<<seconds<<"}\n";
}
