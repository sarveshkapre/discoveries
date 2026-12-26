// Exhaustive reference check from dot products. No lattice parametrization.
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cmath>
#include <cassert>
#include <set>
#include <array>
using namespace std;
struct Point { int x,y,z; };
int chi(int m) { return m%3==0 ? 0 : m%3==1 ? 1 : -1; }
int divisor_sum(int n) {
  int a=0;
  for (int d=1; d<=n; ++d) if(n%d==0) a+=chi(d);
  return a;
}
int normals(int d) {
  if (!(d%2)) return 0;
  int r=d;
  for(int p=3;p<=d;p+=2) {
    if(d%p) continue;
    r=r/p*(p-chi(p));
    do d/=p; while(d%p==0);
  }
  return 8*r;
}
int gcd3(int a,int b,int c) {return gcd(a,gcd(b,c));}
// Rotate and reflect all three vertices under every signed coordinate
// permutation. Sort vertices only after the same transform is applied.
using Triple=array<array<int,3>,3>;
Triple canonical(Point a,Point b){
  array<int,3> p{0,1,2};
  Triple base={{{a.x,a.y,a.z},{b.x,b.y,b.z},{-a.x-b.x,-a.y-b.y,-a.z-b.z}}};
  Triple best=base;
  do {
    for(int mask=0;mask<8;++mask){
      Triple z;
      for(int i=0;i<3;++i)for(int j=0;j<3;++j)
        z[i][j]=base[i][p[j]]*((mask>>j&1)?-1:1);
      sort(z.begin(),z.end());
      best=min(best,z);
    }
  }while(next_permutation(p.begin(),p.end()));
  return best;
}
int exceptions(int d){
  if(!(d%2))return 0;
  int z=1;
  for(int p=3;p<=d;p+=2){
    if(d%p)continue;
    if(p%8!=1 && p%8!=3)return 0;
    if(p!=3)z*=2;
    do d/=p;while(d%p==0);
  }
  return z;
}
bool square(int n){int r=(int)sqrt(n);return r*r==n;}
int main(int argc,char**argv) {
  const int bound=argc>1 ? stoi(argv[1]) : 1600;
  assert(0<bound && bound<=10000);
  int r=(int)sqrt(2*bound);
  vector<vector<Point>> pts(bound+1);
  for(int x=-r;x<=r;x++)for(int y=-r;y<=r;y++)for(int z=-r;z<=r;z++) {
    int nn=x*x+y*y+z*z;
    if(nn>0 && nn%2==0 && nn<=2*bound) pts[nn/2].push_back({x,y,z});
  }
  long long total=0,orbit_total=0,primitive_orbits=0;
  vector<int> h0(bound+1);
  for(int n=1;n<=bound;n++) {
    set<Triple> sets,primsets;
    int correction=0,primcorr=0;
    int pairs=0, predicted=0, primitive=0,prim_pred=0;
    vector<int> orbits(r+1,0);
    for(auto a:pts[n])for(auto b:pts[n]) {
      if(a.x*b.x+a.y*b.y+a.z*b.z!=-n)continue;
      pairs++;
      Triple orbit=canonical(a,b);
      sets.insert(orbit);
      if(gcd(gcd3(a.x,a.y,a.z),gcd3(b.x,b.y,b.z))==1){ primitive++; primsets.insert(orbit); }
      int g=gcd3(a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x);
      assert(n%g==0 && n/g<=r);
      orbits[n/g]++;
    }
    for(int d=1;d<=r;d++) {
      int t=n%(d*d)==0 ? divisor_sum(n/(d*d))*normals(d) : 0;
      assert(orbits[d]==6*t);
      predicted+=t;
      if(n%(d*d)==0){
        correction+=exceptions(d);
        if(n==d*d||n==3*d*d)primcorr+=exceptions(d);
      }
    }
    int q=n;
    prim_pred=8;
    for(int p=2;p<=q;p++){
      if(q%p)continue;
      int e=0;
      while(q%p==0){q/=p;e++;}
      int f=0;
      if(p!=2){
        if(e%2) f=1+chi(p);
        else f=p+chi(p)*chi(p);
        // Even exponent >=2 has local factor p+chi(p)^2
        for(int i=1;i<=(e-1)/2;i++) f*=p;
      }
      prim_pred*=f;
    }
    assert(pairs==6*predicted);
    if(primitive!=6*prim_pred){cerr<<"primitive mismatch "<<n<<" "<<primitive/6<<" "<<prim_pred<<endl;return 1;}
    if(n<=20||n%200==0)cout<<n<<" "<<predicted<<" "<<primitive/6<<"\n";
    int rhs=predicted+16*divisor_sum(n);
    if(square(n)||(n%3==0&&square(n/3)))rhs+=24*correction;
    if(int(sets.size())*48!=rhs){cerr<<"orbit mismatch at "<<n<<" got "<<sets.size()<<" expected "<<rhs<<"/48"<<endl;return 1;}
    h0[n]=divisor_sum(n);
    for(int d=2;d*d<=n;++d)if(n%(d*d)==0)h0[n]-=h0[n/(d*d)];
    assert(48*int(primsets.size())==prim_pred+16*h0[n]+24*primcorr);
    primitive_orbits+=primsets.size();
    orbit_total+=sets.size();
    total+=predicted;
  }
  cout<<"all norms 1.."<<bound<<" checked, "<<total<<" unordered sets, "<<orbit_total<<" orbits, "<<primitive_orbits<<" primitive orbits\n";
}
