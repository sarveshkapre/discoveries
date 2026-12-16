// Seven vertices. Each edge may be red, blue, or both.
// How many ordered disjoint red and blue triangles can there be?
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using P = array<int,7>;
int edge(int i,int j) {
    if(j<i)swap(i,j);
    return j*(j-1)/2+i;
}
int main(){
    vector<pair<int,int>> triangles; // vertex set, edge set
    for(int i=0;i<7;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
        int E=(1<<edge(i,j))|(1<<edge(i,k))|(1<<edge(j,k));
        triangles.push_back({(1<<i)|(1<<j)|(1<<k),E});
    }
    vector<array<int,21>> perms;
    P p={0,1,2,3,4,5,6};
    do {
        array<int,21> images;
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)
            images[edge(i,j)]=1<<edge(p[i],p[j]);
        perms.push_back(images);
    } while(next_permutation(p.begin(),p.end()));
    vector<char> seen(1<<21);
    int graphs=0;
    array<int,22> cap={};
    for(int R=0;R<(1<<21);R++)if(!seen[R]){
        ++graphs;
        for(auto& g:perms){
            int t=0;
            for(int a=R;a;a&=a-1)t|=g[__builtin_ctz(unsigned(a))];
            seen[t]=1;
        }
        // Blue is the complement plus a subset of the red edges.
        array<int,21> index={};int m=0;
        for(int i=0;i<21;i++)if(R>>i&1)index[i]=1<<(m++);
        vector<int> H(1<<m);
        for(auto [v,e]:triangles){
            int required=0;
            for(int a=e&R;a;a&=a-1)required|=index[__builtin_ctz(unsigned(a))];
            for(auto [w,f]:triangles)if(!(v&w)&&(f&R)==f)++H[required];
        }
        // Sum over all required subsets contained in a chosen shared set.
        for(int b=1;b<(1<<m);b*=2)
            for(int i=0;i<(1<<m);i+=2*b)
                for(int j=i;j<i+b;j++)H[j+b]+=H[j];
        for(int i=0;i<(1<<m);i++){
            int d=__builtin_popcount(unsigned(i));
            cap[d]=max(cap[d],H[i]);
        }
    }
    if(graphs!=1044||cap[21]!=140)return 2;
    cout<<graphs;
    for(int x:cap)cout<<' '<<x;
    cout<<'\n';
}
