// Small exact controls for the two new inequalities used by the certificate.
#include <random>
#define SEVEN_GEOMETRY_LIBRARY
#include "prove.cpp"

void checkTwins(){
    int checked=0,withoutCenter=0;
    for(int m:{2,3})for(int n=2;n<=6;++n){
        int full=(1<<n)-1;
        for(int truth=0;truth<(1<<(m*n));++truth){
            array<unsigned,3> hit{};
            bool valid=true;
            for(int r=0;r<m;++r){
                hit[r]=(truth>>(n*r))&full;
                if(2*popcount(hit[r])<=n)valid=false;
                for(int s=0;s<r;++s)if(popcount(hit[r]&hit[s])>1)valid=false;
            }
            if(!valid)continue;
            for(unsigned centers=0;centers<=unsigned(full);++centers){
                unsigned available=full&~centers;
                for(unsigned keep=available;;keep=(keep-1)&available){
                    int total=0,best=0;
                    for(int r=0;r<m;++r){
                        int contribution=2*popcount(keep&hit[r])-popcount(keep)
                                         -popcount(centers&~hit[r]);
                        total+=contribution;best=max(best,contribution);
                    }
                    if(centers){
                        if(total>1 || total>best)throw logic_error("unsafe representative");
                        ++checked;
                    }else if(total>best)++withoutCenter;
                    if(!keep)break;
                }
            }
        }
    }
    if(!checked||!withoutCenter)throw logic_error("empty control");
    cout<<"Twins: "<<checked<<" marked cases checked; "<<withoutCenter
        <<" unmarked cases would lose score if forced to one representative.\n";
}
using Point=array<int,3>;
void checkMoments(int q){
    vector<Point> points;
    for(int a=0;a<q;++a)for(int b=0;b<q;++b)points.push_back({1,a,b});
    for(int a=0;a<q;++a)points.push_back({0,1,a});
    points.push_back({0,0,1});
    Plane plane(q);
    vector<uint64_t> line;
    for(auto x:points){
        uint64_t m=0;
        for(unsigned i=0;i<points.size();++i){
            auto y=points[i];
            if((x[0]*y[0]+x[1]*y[1]+x[2]*y[2])%q==0)m|=uint64_t(1)<<i;
        }
        line.push_back(m);
    }
    int tested=0;
    auto verify=[&](uint64_t selected){
        vector<int> degrees;
        for(uint64_t pts:line)degrees.push_back(popcount(pts&selected));
        sort(degrees.begin(),degrees.end(),greater<int>());
        int score=0;
        for(int j=0;j<=plane.size;++j){
            if(score>plane.incidences[popcount(selected)][j])throw logic_error("incidence ceiling too small");
            if(j<plane.size)score+=degrees[j];
            ++tested;
        }
    };
    if(q<=3)for(uint64_t x=0;x<(uint64_t(1)<<plane.size);++x)verify(x);
    else {
        mt19937 rng(768);
        vector<int> permutation(plane.size);
        for(int i=0;i<plane.size;++i)permutation[i]=i;
        for(int trial=0;trial<256;++trial){
            shuffle(permutation.begin(),permutation.end(),rng);
            uint64_t x=0;verify(x);
            for(int p:permutation){x|=uint64_t(1)<<p;verify(x);}
        }
    }
    cout<<"Order "<<q<<": "<<tested<<" incidence bounds checked against exact best line selections.\n";
}
int main(){
    checkTwins();
    for(int q:{2,3,7})checkMoments(q);
}
