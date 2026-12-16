#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>
using Perm = std::array<int,6>;
int code(const Perm& p,int n){
    int value=0;
    for(int i=0;i<n;i++)value=7*value+p[i]+1;
    return value;
}
int lis(const Perm& p,int n){
    int tails[6],length=0;
    for(int i=0;i<n;i++){
        int* at=std::lower_bound(tails,tails+length,p[i]);
        if(at==tails+length)++length;
        *at=p[i];
    }
    return length;
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    std::ofstream out(argv[1]);
    out<<"n,perms,best,u,v,reverse,random,union,route1,route0,all_orientations\n";
    for(int n=3;n<=6;n++){
        Perm p={};std::iota(p.begin(),p.begin()+n,0);
        std::vector<Perm> ps;std::map<int,int> index;
        do{index[code(p,n)]=int(ps.size());ps.push_back(p);}while(std::next_permutation(p.begin(),p.begin()+n));
        const int N=ps.size();std::vector<int> lengths(N),product(N*N);std::vector<int> tails(n+1);
        for(int i=0;i<N;i++){
            lengths[i]=lis(ps[i],n);
            for(int j=1;j<=lengths[i];j++)tails[j]++;
            for(int j=0;j<N;j++){
                Perm q={};for(int k=0;k<n;k++)q[k]=ps[i][ps[j][k]];
                product[i*N+j]=index.at(code(q,n));
            }
        }
        int best=0,bu=0,bv=0,n1=0,reverse=0,rand_score=0,upper=0;
        for(int k=1;k<=n;k++)upper+=std::min(N,2*tails[k]);
        std::mt19937 rng(2971+n);
        const int ru=rng()%N,rv=rng()%N;
        for(int u=0;u<N;u++){
            std::vector<int> composed(N);
            for(int i=0;i<N;i++)composed[i]=product[i*N+u];
            for(int v=0;v<N;v++){
                int total=0,route1=0;
                for(int i=0;i<N;i++){
                    int second=lengths[product[v*N+composed[i]]];total+=std::max(lengths[i],second);
                    route1+=second>lengths[i];
                }
                if(u==0 && v==N-1)reverse=total;
                if(u==ru && v==rv)rand_score=total;
                if(total>best){best=total;bu=u;bv=v;n1=route1;}
            }
        }
        if(best>upper)throw std::runtime_error("union cap exceeded");
        out<<n<<','<<N<<','<<best<<','<<bu<<','<<bv<<','<<reverse<<','<<rand_score<<','<<upper<<','<<n1<<','<<(N-n1)<<','<<N*N<<'\n';
        out.flush();std::cout<<n<<" best "<<best<<" of "<<n*N<<" union "<<upper<<std::endl;
    }
}
