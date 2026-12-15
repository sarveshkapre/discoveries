// Exact consecutive interlacing for the ordinary Eulerian matrix square.
// C++17 and GMP.  Usage: ./interlace 1024 [table]
// The optional table has one line n j left right for each separator.
// Indices j start at one. Positive coordinates are reciprocals of negative ones.
#include <gmpxx.h>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using Z = mpz_class;
using Row = std::vector<Z>;
using I = std::int64_t;
using Pair = std::pair<I, I>;
constexpr I unit = I(1) << 38;
constexpr int guard = 48;
static_assert(sizeof(unsigned long) >= 8, "requires 64-bit unsigned long");
I signs = 0, fallback = 0;

void require(bool b, const char *message) {
  if (!b) {
    std::cerr << "FAILED: " << message << '\n';
    std::exit(1);
  }
}

// For x <= 0 put T(x) = (2*unit - ((-x)%unit))/2^(39+((-x)/unit)).
// For x > 0 use T(x)=1/T(-x), evaluating the reversed polynomial.
// Signed coefficients are scaled by 2^guard. Each floor step loses
// less than one unit and multiplies prior error by at most one.
int sign(const Row &q, I x) {
  ++signs;
  const I a = x > 0 ? x : -x;
  const unsigned long y = 2 * unit - a % unit;
  const unsigned long h = 39 + a / unit;
  const int n = int(q.size());
  const int first = x > 0 ? 0 : n-1, step = x > 0 ? 1 : -1;
  Z v = q[first];
  for (int d = 1; d < n; ++d) {
    mpz_mul_ui(v.get_mpz_t(), v.get_mpz_t(), y);
    mpz_fdiv_q_2exp(v.get_mpz_t(), v.get_mpz_t(), h);
    v += q[first+d*step];
  }
  if (v > 0) return 1;
  if (v <= -n) return -1;
  // Ambiguous or possibly zero. Compute the denominator-cleared value.
  ++fallback;
  v = q[first];
  Z z;
  for (int d = 1; d < n; ++d) {
    mpz_mul_2exp(z.get_mpz_t(), q[first+d*step].get_mpz_t(), h*d);
    mpz_mul_ui(v.get_mpz_t(), v.get_mpz_t(), y);
    v += z;
  }
  return mpz_sgn(v.get_mpz_t());
}

// Keep the old sign change, with the new sign prescribed at both ends.
Pair refine(const Row &old, const Row &next, Pair p, int before) {
  I l = p.first, r = p.second;
  int left = sign(next, l), right = sign(next, r);
  while (left != -before || right != -before) {
    require(r-l > 1, "grid resolution");
    I mid = l + (r-l)/2;
    int s = sign(old, mid);
    if (s == before) {
      l = mid;
      left = sign(next, l);
    } else if (s == -before) {
      r = mid;
      right = sign(next, r);
    } else {
      require(mid-l >= 2 && r-mid >= 2, "root on grid");
      l += (mid-l)/2;
      r -= (r-mid)/2;
      left = sign(next, l);
      right = sign(next, r);
    }
  }
  require(l < r && sign(old,l) == before && sign(old,r) == -before,
          "old signs");
  return {l,r};
}

int main(int argc, char **argv) {
  if (argc < 2 || argc > 3 || (argc==3 && std::string(argv[2])!="table"))
    return 2;
  const int N = std::stoi(argv[1]);
  require(2 <= N && N <= 2048, "row range");
  const I edge = 8256 * unit;
  std::vector<Row> A(1);
  Row old;
  std::vector<Pair> brackets;
  I separators = 0;
  Z factorial = 1;
  for (int n = 1; n <= N; ++n) {
    Row a(n);
    a[0] = a[n-1] = 1;
    for (int k = 2; k < n; ++k)
      a[k-1] = k*A[n-1][k-1] + (n+1-k)*A[n-1][k-2];
    A.push_back(std::move(a));
    Row q(n);
    for (int k = 1; k <= n; ++k)
      for (int j = 0; j < k; ++j)
        mpz_addmul(q[j].get_mpz_t(), A[n][k-1].get_mpz_t(),
                   A[k][j].get_mpz_t());
    factorial *= n;
    require(q.front()==factorial && q.back()==1, "matrix endpoints");
    for (int j = 0; j < n; ++j) {
      require(q[j] > 0, "positive coefficients");
      if (j%2) q[j] = -q[j];
      q[j] <<= guard;
    }
    if (n > 1) {
      require(int(brackets.size()) == n-2, "old bracket count");
      require(sign(q,-edge)==1 && sign(q,edge)==(n%2 ? 1 : -1), "ends");
      std::vector<Pair> gaps;
      I start = -edge;
      int j = 0;
      for (Pair p : brackets) {
        auto [l,r] = refine(old, q, p, (j%2 ? -1 : 1));
        require(start < l, "disjoint separators");
        gaps.emplace_back(start,l);
        start = r;
        ++j;
        ++separators;
        if (argc==3) std::cout << n << ' ' << j << ' ' << l << ' ' << r << '\n';
      }
      require(start < edge, "last gap");
      gaps.emplace_back(start,edge);
      brackets = std::move(gaps);
    }
    old = std::move(q);
    if (n==N || n%50==0 || n==352) {
      require(separators==I(n-1)*(n-2)/2, "separator count");
      std::cerr << "through " << n << " rows, " << n-1 << " interlacings, "
                << separators << " separators, " << signs << " signs, "
                << fallback << " full evaluations\n";
    }
  }
  require(std::cout.good(), "write");
}
