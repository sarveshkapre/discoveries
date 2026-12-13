#include "prefix.hpp"

#include <algorithm>
#include <bit>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <vector>

constexpr int tail_size = 5;
constexpr int subsets = 1 << tail_size;
using Tail = std::array<Int, tail_size>;
using Wide = __int128_t;
using WideWeights = std::array<Wide, 6>;

struct Box {
  Tail low;
  Tail high;
};

struct Region {
  std::array<Int, subsets> low;
  std::array<Int, subsets> high;
};

struct Bound {
  int subset;
  Int value;
  bool lower;
};

using Witness = std::vector<Bound>;
using DigitRows = std::array<Weights, 6>;

void canonical_boxes(const WideWeights &weights, int index, Wide limit, Box box,
                     std::vector<Box> &result) {
  const Int last = static_cast<Int>((limit - 1) / weights[index]);
  if (index == 0) {
    box.high[0] = last;
    result.push_back(box);
    return;
  }
  if (last > 0) {
    box.high[index] = last - 1;
    canonical_boxes(weights, index - 1, weights[index], box, result);
  }
  box.low[index] = box.high[index] = last;
  canonical_boxes(weights, index - 1, limit - last * weights[index], box, result);
}

DigitRows radix_rows(const WideWeights &weights) {
  DigitRows rows{};
  for (int i = 1; i < 6; ++i) {
    Wide rest = weights[i];
    for (int j = i - 1; j >= 0; --j) {
      rows[i][j] = static_cast<Int>(rest / weights[j]);
      rest %= weights[j];
    }
  }
  return rows;
}

template <size_t size>
std::array<Int, 1 << size> subset_sums(const std::array<Int, size> &digits) {
  std::array<Int, 1 << size> sums{};
  for (size_t mask = 1; mask < sums.size(); ++mask) {
    const int bit = std::countr_zero(mask);
    sums[mask] = sums[mask ^ (1 << bit)] + digits[bit];
  }
  return sums;
}

bool empty(const Region &r) {
  for (int mask = 1; mask < subsets; ++mask) {
    if (r.low[mask] > r.high[mask]) return true;
  }
  return false;
}

bool implies(const Region &r, Bound b) {
  return b.lower ? b.value <= r.low[b.subset] : r.high[b.subset] <= b.value;
}

Bound complement(Bound b) {
  return {b.subset, b.value + (b.lower ? -1 : 1), !b.lower};
}

void restrict(Region &r, Bound bound) {
  if (bound.lower) {
    r.low[bound.subset] = std::max(r.low[bound.subset], bound.value);
  } else {
    r.high[bound.subset] = std::min(r.high[bound.subset], bound.value);
  }
  for (int pass = 0; pass < tail_size && !empty(r); ++pass) {
    bool changed = false;
    const auto lower = [&](int mask, Int v) {
      if (v < r.high[mask]) {
        r.high[mask] = v;
        changed = true;
      }
    };
    const auto raise = [&](int mask, Int v) {
      if (v > r.low[mask]) {
        r.low[mask] = v;
        changed = true;
      }
    };
    for (int a = 1; a < subsets; ++a) {
      for (int b = a + 1; b < subsets; ++b) {
        if (a & b) continue;
        const int c = a | b;
        raise(c, r.low[a] + r.low[b]);
        lower(c, r.high[a] + r.high[b]);
        raise(a, r.low[c] - r.high[b]);
        lower(a, r.high[c] - r.low[b]);
        raise(b, r.low[c] - r.high[a]);
        lower(b, r.high[c] - r.low[a]);
      }
    }
    if (!changed) break;
  }
}

std::optional<Tail> integer_point(const Region &r) {
  if (empty(r)) return {};
  Tail candidate{};
  for (int i = tail_size - 1; i >= 0; --i) {
    const int mask = 1 << i;
    const Int lo = r.low[mask], hi = r.high[mask];
    candidate[i] = lo;
    if (lo == hi) continue;
    Region left = r, right = r;
    const Bound middle{mask, lo + (hi - lo) / 2, false};
    restrict(left, middle);
    if (auto point = integer_point(left)) return point;
    restrict(right, complement(middle));
    return integer_point(right);
  }
  const auto sums = subset_sums(candidate);
  for (int mask = 1; mask < subsets; ++mask) {
    if (sums[mask] < r.low[mask] || sums[mask] > r.high[mask]) return {};
  }
  return candidate;
}

struct CarrySearch {
  const WideWeights &weights;
  const DigitRows &rows;
  const Box &box;
  Region region;
  Int h;
  Int copies;
  std::vector<Witness> witnesses;
  WideWeights min_tail{};
  WideWeights max_tail{};

  void add_witness(const Weights &offsets) {
    Tail reduced{};
    std::copy_n(offsets.begin(), tail_size, reduced.begin());
    const auto sums = subset_sums(reduced);
    const Int positive = h - std::max(0LL, offsets[5]);
    const Int negative = h - copies + std::min(0LL, offsets[5]);
    if (std::min(positive, negative) < 0) return;
    Witness witness;
    for (int mask = 1; mask < subsets; ++mask) {
      const Bound hi{mask, floor_div(positive - sums[mask], copies), false};
      const Bound lo{mask, ceil_div(-negative - sums[mask], copies), true};
      if (implies(region, complement(hi)) || implies(region, complement(lo))) return;
      if (!implies(region, hi)) witness.push_back(hi);
      if (!implies(region, lo)) witness.push_back(lo);
    }
    witnesses.push_back(std::move(witness));
  }

  void enumerate(int index, const Weights &offsets, Int pos_min, Int neg_min) {
    if (pos_min > h || neg_min > h - copies) return;
    if (index == 0) {
      add_witness(offsets);
      return;
    }
    Wide offset_tail = 0;
    for (int j = 0; j < index; ++j) offset_tail += offsets[j] * weights[j];
    const Wide next = weights[index - 1];
    const Wide w = weights[index];
    const Wide bottom = copies * min_tail[index] + offset_tail - h * next;
    const Wide top = copies * max_tail[index] + offset_tail + (h - copies) * next;
    const Int first = static_cast<Int>(bottom / w + (bottom % w > 0));
    const Int last = static_cast<Int>(top / w - (top % w < 0));
    for (Int carry = first; carry <= last; ++carry) {
      Weights shifted = offsets;
      shifted[index] += carry;
      for (int j = 0; j < index; ++j) shifted[j] -= carry * rows[index][j];
      const Int lo = shifted[index] + (index == 5 ? 0 : copies * box.low[index]);
      const Int hi = shifted[index] + (index == 5 ? 0 : copies * box.high[index]);
      enumerate(index - 1, shifted, pos_min + std::max(lo, 0LL), neg_min - std::min(hi, 0LL));
    }
  }

  void add_copies(Int copies_to_test, Int block) {
    copies = copies_to_test;
    Weights offsets{};
    offsets[5] = copies * block;
    for (int i = 0; i < tail_size; ++i) {
      min_tail[i + 1] = min_tail[i] + box.low[i] * weights[i];
      max_tail[i + 1] = max_tail[i] + box.high[i] * weights[i];
    }
    enumerate(5, offsets, 0, 0);
  }
};

struct GapSearch {
  const std::vector<Witness> &witnesses;
  size_t nodes = 0;

  std::optional<Tail> find(const Region &r, const std::vector<size_t> &allowed) {
    if (empty(r)) return {};
    if (++nodes > 500000) throw std::runtime_error("coverage search reached its node limit");
    std::vector<size_t> live;
    size_t closest = 2 * subsets;
    Bound split{};
    for (size_t i : allowed) {
      bool possible = true;
      size_t unknown = 0;
      Int worst = -1;
      Bound next{};
      for (Bound bound : witnesses[i]) {
        if (implies(r, bound)) continue;
        if (implies(r, complement(bound))) {
          possible = false;
          break;
        }
        ++unknown;
        const Int deficit = bound.lower ? bound.value - r.low[bound.subset]
                                        : r.high[bound.subset] - bound.value;
        if (deficit > worst) {
          worst = deficit;
          next = bound;
        }
      }
      if (!possible) continue;
      if (unknown == 0) return {};
      live.push_back(i);
      if (unknown < closest) {
        closest = unknown;
        split = next;
      }
    }
    if (live.empty()) return integer_point(r);
    Region yes = r, no = r;
    restrict(yes, split);
    restrict(no, complement(split));
    if (auto point = find(no, live)) return point;
    return find(yes, live);
  }

  std::optional<Tail> least(Region region, bool only_decide) {
    std::vector<size_t> allowed(witnesses.size());
    std::iota(allowed.begin(), allowed.end(), 0);
    auto point = find(region, allowed);
    if (!point || only_decide) return point;
    for (int i = tail_size - 1; i >= 0; --i) {
      const int mask = 1 << i;
      Int lo = region.low[mask], hi = (*point)[i];
      while (lo < hi) {
        const Int mid = lo + (hi - lo) / 2;
        Region left = region;
        restrict(left, {mask, mid, false});
        if (auto earlier = find(left, allowed)) {
          point = earlier;
          hi = (*point)[i];
        } else {
          lo = mid + 1;
        }
      }
      restrict(region, {mask, lo, false});
      restrict(region, {mask, lo, true});
    }
    return point;
  }
};

std::optional<Wide> gap_in_block(const WideWeights &weights, const DigitRows &rows,
                                const std::vector<Box> &boxes, Int h, Int p,
                                bool one_copy, bool only_decide) {
  std::optional<Wide> least;
  for (const auto &box : boxes) {
    const Wide block = p * weights[5];
    const Wide lower = block + std::inner_product(box.low.begin(), box.low.end(), weights.begin(), Wide{0});
    if (least && lower >= *least) continue;
    const Region region{subset_sums(box.low), subset_sums(box.high)};
    CarrySearch carries{weights, rows, box, region, h, 0, {}};
    for (Int s = 1; s <= (one_copy ? 1 : h / p); ++s) {
      carries.add_copies(s, p);
      if (std::ranges::any_of(carries.witnesses, [](const auto &witness) { return witness.empty(); })) {
        break;
      }
    }
    GapSearch gaps{carries.witnesses};
    if (auto point = gaps.least(region, only_decide)) {
      const Wide value = block + std::inner_product(point->begin(), point->end(), weights.begin(), Wide{0});
      if (only_decide) return value;
      least = least ? std::min(*least, value) : value;
    }
  }
  return least;
}

Wide first_gap_box(const WideWeights &weights, Int h, bool one_copy) {
  std::vector<Box> boxes;
  canonical_boxes(weights, tail_size - 1, weights[5], {}, boxes);
  const auto rows = radix_rows(weights);
  Int low = 1, high = h + 1;
  // A collision at a larger block translates downward if its highest signed
  // count stays nonnegative. The bound on the lower tail ensures this for
  // every quotient at least one when h*w4 < 2*w5.
  if (h * weights[4] < 2 * weights[5]) {
    while (low < high) {
      const Int mid = low + (high - low) / 2;
      if (gap_in_block(weights, rows, boxes, h, mid, one_copy, true)) high = mid;
      else low = mid + 1;
    }
  } else {
    while (!gap_in_block(weights, rows, boxes, h, low, one_copy, true)) ++low;
  }
  return *gap_in_block(weights, rows, boxes, h, low, one_copy, false);
}

std::string decimal(Wide value) {
  std::string digits;
  do {
    digits.push_back(static_cast<char>('0' + value % 10));
    value /= 10;
  } while (value > 0);
  std::ranges::reverse(digits);
  return digits;
}

int main(int argc, char **argv) {
  if (argc < 3) return 1;
  AffineDigits digits{};
  if (!read_digits(argv[1], digits)) return 2;
  for (int i = 2; i < argc; ++i) {
    char *end = nullptr;
    const Int h = std::strtoll(argv[i], &end, 10);
    if (*end || h < 1 || h > 100000) return 3;
    const auto weights = prefix<Wide>(h, digits);
    try {
      const Wide value = first_gap_box(weights, h, false);
      const Wide first = first_gap_box(weights, h, true);
      std::cout << h << ' ' << decimal(value) << ' ' << std::setprecision(12)
                << static_cast<double>(value) / static_cast<double>(Wide{h}*h*h*h*h*h);
      Wide rest = value;
      for (auto j = weights.rbegin(); j != weights.rend(); ++j) {
        std::cout << ' ' << static_cast<Int>(rest / *j);
        rest %= *j;
      }
      std::cout << ' ' << decimal(first) << '\n' << std::flush;
    } catch (const std::runtime_error &error) {
      std::cerr << "h=" << h << ": " << error.what() << '\n';
      return 4;
    }
  }
}
