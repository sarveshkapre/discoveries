// Standalone verifier for the inequalities in the separator table.
// Rebuild Eulerian numbers by inclusion-exclusion and symmetry.  This file
// does not run the bracket search or use its sign routine.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <string>
#include <cstdint>
using Big = mpz_class;
using Vec = std::vector<Big>;
using Index = std::int64_t;
static_assert(sizeof(unsigned long) >= 8, "64-bit word required");
static constexpr Index D = Index(1) << 38;
static constexpr Index bound = 8256*D;
static Index tested = 0;

static void insist(bool ok) {
  if (!ok) { std::cerr << "certificate failure after " << tested << " signs\n"; std::exit(1); }
}

Vec coefficients(int n) {
  Vec a(n), bin(n+1), powers(n+1);
  bin[0] = 1;
  for (int i=1; i<=(n+1)/2; i++) {
    bin[i] = bin[i-1]*(n+2-i)/i;
    mpz_ui_pow_ui(powers[i].get_mpz_t(),i,n);
    for(int j=0; j<i; j++) {
      if (j%2) a[i-1] -= bin[j]*powers[i-j];
      else a[i-1] += bin[j]*powers[i-j];
    }
    insist(a[i-1]>0);
    a[n-i]=a[i-1];
  }
  return a;
}

// All coefficients are positive and multiplied by 2^32. Horner steps at
// the negative argument subtract the floor of the product. Absolute error
// stays below the number of coefficients since the magnitude is at most 1.
static void check(const Vec &p, Index index, int expected) {
  insist(-bound<=index && index<=bound);
  const Index dist = index<0 ? -index : index;
  const unsigned long factor = 2*D - dist % D;
  const unsigned long bits = 39 + dist / D;
  const int n = int(p.size());
  Big b;
  for (int t=0; t<n; ++t) {
    int j = index<=0 ? n-1-t : t;
    b = p[j] - ((b * factor) >> bits);
  }
  if(index>0 && n%2==0) expected=-expected;
  if (expected==1) insist(b>=n);
  else insist(b<=-n);
  ++tested;
}
int main(int argc, char** argv) {
  if (argc!=2) return 2;
  std::ios::sync_with_stdio(false);
  const int N=std::stoi(argv[1]);
  insist(2<=N && N<=2048);
  std::vector<Vec> A;
  Vec old;
  Big fact=1;
  for (int n=1; n<=N; ++n) {
    A.push_back(coefficients(n));
    Vec q(n);
    for (int j=0; j<n; ++j) {
      for (int k=j; k<n; ++k) q[j]+=A[k][j]*A.back()[k];
      q[j]<<=32;
    }
    fact*=n;
    insist(q.front()==(fact<<32) && q.back()==(Big(1)<<32));
    check(q,-bound,1);
    check(q,bound,n%2?1:-1);
    Index prior=-bound;
    for (int i=1; i<=n-2; ++i) {
      int nr, pos;
      Index l,r;
      insist(bool(std::cin>>nr>>pos>>l>>r));
      insist(nr==n && i==pos && prior<l && l<r && r<bound);
      prior=r;
      int after=(i%2 ? -1:1);
      check(old,l,-after); check(old,r,after);
      check(q,l,after); check(q,r,after);
    }
    old.swap(q);
    if(n%100==0 || n==352 || n==N)
      std::cout<<"through "<<n<<" rows, "<<tested<<" separate sign checks"<<std::endl;
  }
  std::string extra;
  insist(!(std::cin>>extra) && std::cin.eof());
  insist(tested==2*Index(N)+2*Index(N-2)*(N-1));
}
