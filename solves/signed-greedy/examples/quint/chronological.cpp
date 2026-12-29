// Direct chronological check of the finite parts in the five-place example.
// The absolute first choice is 1. Output and checkpoints subtract 1.
// Build with C++17. No external libraries or input files are required.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __APPLE__
#include <pthread.h>
#endif
using Z = std::int64_t;
using Four = std::array<Z, 4>;
static constexpr Z M = 10642732642LL, H0 = 1387203LL, G0 = 1773512763LL,
                   X0 = 12416245407LL;
static constexpr Z A = 2151072, B = 806654, ex = -3010649401LL, H = 291290;
static void require(bool ok, int line) {
  if (!ok)
    throw std::runtime_error("bad finite certificate at line " +
                             std::to_string(line));
}
#define check(...) require((__VA_ARGS__), __LINE__)
static Z dot(Four p, Z candidate) {
  return -134442 * p[0] + 134442 * p[1] + 134435 * p[2] - 134428 * p[3] -
         6 * candidate;
}
struct Prefix {
  Z stop;
  std::vector<bool> chosen, marked;
  std::set<Z> far;
  Four p{{1, 2, 3, 4}};
  Z count = 4, peak = 1, minMark = 0, cross = 0, peakOffset = 0;
  explicit Prefix(Z n) : stop(n), chosen(n + 1), marked(n + 1) {
    for (Z i = 0; i < 4; ++i) chosen[i] = true;
  }
  void issue(Z m) {
    if (m < 0) return;
    if (m > stop)
      far.insert(m);
    else
      marked[m] = true;
  }
  // Use 1-based inputs throughout the dot product. A reset starts at
  // X+1. At the first reset, consult the actual older sequence.
  void run(Z X, const Prefix* old) {
    for (auto& x : p) x += X;
    if (stop == B) issue(268886);
    for (Z v = 4; v <= stop; v++) {
      const Z trial = X + 1 + v;
      const Z hit = dot(p, trial), loc = hit - X - 1;
      bool collision = (hit == trial);
      if (0 <= loc && loc < v && chosen[loc]) collision = true;
      if (old && loc < 0 && hit >= 1) {
        const Z i = hit - 1;
        if (i <= old->stop)
          collision = old->chosen[i];
        else if (i < M)
          collision = (i % 3 != 2);
        else if (i == M + 2)
          collision = true;
        else
          check(i == M || i == M + 1 || (i > M + 2 && i < X0));
      }
      if (marked[v] || collision) continue;
      if (trial - p[3] > peak) peak = trial - p[3], peakOffset = v;
      if (loc <= -G0) {
        ++cross;
        if (X) check(loc == ex && v == 291294);
      }
      minMark = std::min(minMark, loc);
      issue(loc);
      p = {p[1], p[2], p[3], trial};
      chosen[v] = true;
      count++;
    }
    check((p == Four{X + stop - 4, X + stop - 2, X + stop - 1, X + stop + 1}));
    for (Z j = 0; j <= stop; j++) check(!(marked[j] && chosen[j]));
    std::cout << "base " << X << " cutoff " << stop << " choices " << count
              << " peak " << peak << " ending " << peakOffset
              << " minimum mark " << minMark << "\n";
    std::cout << "pending";
    for (Z z : far) std::cout << " " << z;
    std::cout << "\n";
  }
  void column(Z hole) const {
    check(!chosen[hole]);
    for (Z i = hole + 6; i <= stop; i += 6) check(chosen[i]);
  }
};
int main() {
#ifdef __APPLE__
  if (pthread_set_qos_class_self_np(QOS_CLASS_BACKGROUND, 0) != 0) return 3;
#endif
  std::cout << std::unitbuf;
  Prefix init(A);
  init.run(0, nullptr);
  init.column(H0);
  check(init.far == std::set<Z>{2151074, 2151077, 2510991983LL, 2732173124LL,
                                3011926595LL, 3013808783LL, 9122248904LL, M});
  check(init.count == 1235346 && init.peak == 79155);
  for (Z v = A - 10; v <= A; v++) check(init.chosen[v] == (v % 3 != 2));
  check(M % 3 == 1 && (M + 23 - 2 * 134442 - H0) == 6 * G0 && X0 == M + 2 + G0);
  check(X0 + ex > A && X0 + ex < M && (X0 + ex) % 3 == 2);
  Prefix tab(B), first(B);
  tab.run(0, nullptr);
  tab.column(H);
  first.run(X0, &init);
  first.column(H);
  check(first.chosen == tab.chosen && first.marked == tab.marked &&
        first.far == tab.far);
  check(tab.far == std::set<Z>{806656, 806659, 3011254336LL});
  check(tab.cross == 1 && tab.minMark == ex && tab.peak == 22398 &&
        tab.count == 500417);
  for (Z v = B - 10; v <= B; v++) check(tab.chosen[v] == (v % 3 != 1));
  const Z rel = 134442 * G0 + 3 - 134442;
  const Z next = 22407 * G0 - 115765;
  check(rel % 6 == 3 && rel + 23 - 2 * 134442 - H == 6 * next);
  check(next == 39739100364776LL);
  std::cout << "first gap " << G0 << " next gap " << next
            << "\nfinite checks passed\n";
}
