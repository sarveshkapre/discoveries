// Independent stream verifier. No shared code with exceptional_generator.cpp.
// Independently enumerates all four-element U by four nested loops, constructs
// B0 and every inverse-pair extension, and directly verifies every permutation.
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <openssl/sha.h>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
class Reader{
    std::array<unsigned char,1<<20> buffer;
    size_t pos=0,used=0;
    SHA256_CTX hash;
public:
    uint64_t bytes=0;
    Reader(){SHA256_Init(&hash);}
    int next(){
        if(pos==used){
            used=std::fread(buffer.data(),1,buffer.size(),stdin);pos=0;
            if(!used){if(std::ferror(stdin))throw std::runtime_error("input read error");return -1;}
            SHA256_Update(&hash,buffer.data(),used);bytes+=used;
        }
        return buffer[pos++];
    }
    int required(){int x=next();if(x<0)throw std::runtime_error("truncated witness stream");return x;}
    void literal(std::string expected){for(unsigned char x:expected)if(required()!=x)throw std::runtime_error("incorrect stream marker");}
    std::string digest(){
        unsigned char value[SHA256_DIGEST_LENGTH];SHA256_Final(value,&hash);
        std::ostringstream out;for(unsigned char x:value)out<<std::hex<<std::setfill('0')<<std::setw(2)<<(unsigned)x;
        return out.str();
    }
};
bool isprime(int p){if(p<2)return false;for(int i=2;i<=p/i;i++)if(p%i==0)return false;return true;}
int main(){
    try{
        Reader input;input.literal("E475SEQ1");int p=input.required();
        if(p<5||p>61||!isprime(p))throw std::runtime_error("unsupported prime");
        if(input.required()!=0)throw std::runtime_error("unsupported domain mode");
        uint64_t cores=0,cases=0,terms=0,b6=0,b8=0;
        auto start=std::chrono::steady_clock::now();
        for(int a=1;a<p;a++)for(int b=a+1;b<p;b++)for(int c=b+1;c<p;c++)for(int d=c+1;d<p;d++){
            if((a+b+c+d)%p!=1)continue;
            std::array<int,4> unpaired={a,b,c,d};
            std::array<bool,64> inU{},symmetric{};
            for(int x:unpaired)inU[x]=true;
            bool allowed=true;
            for(int x:unpaired){
                if(inU[p-x])allowed=false;
                int v=(p+1-x)%p;
                if(v==0)allowed=false;
                symmetric[v]=true;symmetric[(p-v)%p]=true;
            }
            if(!allowed)continue;
            for(int x:unpaired)if(symmetric[x]||symmetric[p-x])allowed=false;
            if(!allowed)continue;
            for(int x:unpaired)if(input.required()!=x)throw std::runtime_error("wrong or omitted core");
            std::vector<int> optional;
            uint64_t base=0;int bsize=0;
            for(int x=1;x<p;x++){
                if(symmetric[x])bsize++;
                if(inU[x]||symmetric[x])base|=uint64_t(1)<<x;
            }
            for(int x=1;x<p-x;x++)if(!symmetric[x]&&!inU[x]&&!inU[p-x])optional.push_back(x);
            if(bsize==6)b6++;else if(bsize==8)b8++;else throw std::runtime_error("unexpected core size");
            cores++;
            uint64_t number=uint64_t(1)<<optional.size();
            for(uint64_t choice=0;choice<number;choice++){
                uint64_t prescribed=base;
                int expected_length=4+bsize;
                for(size_t index=0;index<optional.size();index++)if(choice&(uint64_t(1)<<index)){
                    int x=optional[index];prescribed|=uint64_t(1)<<x;prescribed|=uint64_t(1)<<(p-x);
                    expected_length+=2;
                }
                int length=input.required();
                if(length!=expected_length)throw std::runtime_error("wrong witness length");
                uint64_t seen_values=0,seen_prefixes=1;
                int total=0;
                for(int step=0;step<length;step++){
                    int x=input.required();
                    if(x==0||x>=p)throw std::runtime_error("entry outside nonzero residues");
                    uint64_t value_bit=uint64_t(1)<<x;
                    if(!(prescribed&value_bit)||(seen_values&value_bit))throw std::runtime_error("not a permutation of exact input set");
                    seen_values|=value_bit;
                    total+=x;if(total>=p)total-=p;
                    uint64_t sum_bit=uint64_t(1)<<total;
                    if(seen_prefixes&sum_bit)throw std::runtime_error("repeated prefix sum including empty prefix");
                    seen_prefixes|=sum_bit;
                }
                if(seen_values!=prescribed||total!=1)throw std::runtime_error("wrong exact set or total");
                cases++;terms+=length;
                if(cases%10000000==0)std::cerr<<"independently checked "<<cases<<" sequences\n";
            }
        }
        input.literal("END475!\n");if(input.next()!=-1)throw std::runtime_error("extra witness data");
        auto seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cout<<"{\n  \"result\": \"PASS\",\n  \"prime\": "<<p<<",\n  \"normalized_total\": 1,\n"
                 <<"  \"normalized_exceptional_U\": "<<cores<<",\n  \"B0_size_6_count\": "<<b6
                 <<",\n  \"B0_size_8_count\": "<<b8<<",\n  \"verified_sets\": "<<cases
                 <<",\n  \"verified_sequence_entries\": "<<terms<<",\n  \"stream_bytes\": "<<input.bytes
                 <<",\n  \"witness_stream_sha256\": \""<<input.digest()<<"\",\n  \"elapsed_seconds\": "<<seconds
                 <<",\n  \"checks\": [\"independent complete domain enumeration\", \"exact input set\", \"permutation\", \"all prefix sums distinct including zero\", \"total sum one\", \"no omitted or extra records\"],\n"
                 <<"  \"scope\": \"All sets A=B union U in F_p*, with U four-element, sum U=1, U disjoint -U, B=-B disjoint U union -U, and B containing every +(1-u) and -(1-u). This alone is not a global conjecture solution.\"\n}\n";
    }catch(const std::exception&e){std::cerr<<"VERIFICATION FAILED: "<<e.what()<<"\n";return 2;}
}
