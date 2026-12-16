// Check every reversed suffix using prefix heights and areas.
// Only future witness feasibility is relaxed. Reaching the bound fails closed.
#include <iostream>
#include <cstdlib>
#include <cstdint>
using namespace std;
constexpr int limit=96;
int v[limit+1], area[limit+1], downs[limit+1], credit[limit+1];
bool step[limit+1];
uint64_t kept[limit+1], died[limit+1];
int q;

void walk(int n, unsigned __int128 hits){
    int g = credit[n];
    if(n && g<=0){ ++died[n];return; }
    int lost=0, pending=0;
    for (int j=1;j<=n;j++){
        if (step[j] && !(hits >> j & 1)){
            // The step j in reverse departs from height v[j]-1.
            int goal=v[j]+1;
            int z=v[n]-goal;
            int r=area[n]-area[j-1]-goal*(n-j+1);
            if(z==0 && r==0) hits|=(static_cast<unsigned __int128>(1)<<j);
            else {
                ++pending;
                int b=q*(goal-lost)-downs[n]-1;
                if(b<0 || b<z || 2*b*b<z*(z+1)-2*r ||
                   2*(b-z)*(b-z)<2*r+z*(z-1)) ++lost;
            }
        }
        if(credit[j]<=q*lost){++died[n];return;}
    }
    if (q*pending<g || n==limit){
        cerr<<"Not certified, reversed prefix ";
        for (int i=1;i<=n;i++)cerr<<(step[i]?'+':'-');
        cerr<<endl;
        exit(1);
    }
    ++kept[n];
    for(int a:{1,-1}){
        step[n+1]=a==1;
        v[n+1]=v[n]+a;
        area[n+1]=area[n]+v[n+1];
        downs[n+1]=downs[n]+(a<0);
        credit[n+1]=q*v[n+1]-downs[n+1];
        walk(n+1,hits);
    }
}
int main(int argc, char** argv){
    if(argc!=2)return 2;
    q=atoi(argv[1]);
    if(q<1 || q>5)return 2;
    walk(0,0);
    int last=0;
    uint64_t alive=0,dead=0;
    cout<<"depth kept rejected\n";
    for(int i=0;i<=limit;i++){
        if(kept[i]+died[i])cout<<i<<" "<<kept[i]<<" "<<died[i]<<"\n";
        if(kept[i])last=i;
        if(i>0&&kept[i]+died[i]!=2*kept[i-1])return 3;
        alive+=kept[i];dead+=died[i];
    }
    if(dead!=1+alive)return 4;
    cout<<"q="<<q<<" kept="<<alive<<" rejected="<<dead<<" deepest="<<last<<"\n";
}
