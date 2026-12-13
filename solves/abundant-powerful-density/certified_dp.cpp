// Propagate lower probability weights using exact fixed-point integers.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Weight = uint64_t;
using Product = __uint128_t;
using Law = std::vector<std::pair<unsigned, Weight>>;

constexpr Weight unit = Weight(1) << 60;

Weight lower_product(Weight a, Weight b) {
  return (Product(a) * b) >> 60;
}

Law read_law(std::istream& stream) {
  unsigned size;
  if (!(stream >> size)) throw std::runtime_error("Missing law length.");
  Law law(size);
  Weight sum = 0;
  for (auto& [shift, weight] : law) {
    if (!(stream >> shift >> weight) || weight > unit - sum)
      throw std::runtime_error("Invalid law.");
    sum += weight;
  }
  return law;
}

Weight propagate(const std::vector<Law>& laws, unsigned threshold,
                 std::vector<Weight>& state) {
  state.assign(threshold, 0);
  state[0] = unit;
  std::vector<Weight> next(threshold);
  Weight absorbed = 0;
  for (const auto& law : laws) {
    std::fill(next.begin(), next.end(), 0);
    for (const auto [shift, probability] : law) {
      if (!probability) continue;
      const unsigned below = shift < threshold ? threshold - shift : 0;
      for (unsigned i = 0; i < below; ++i)
        next[i + shift] += lower_product(state[i], probability);
      Weight running = 0;
      for (unsigned i = below; i < threshold; ++i) running += state[i];
      absorbed += lower_product(running, probability);
    }
    state.swap(next);
  }
  return absorbed;
}

int main(int argc, char** argv) {
  if (argc != 2) throw std::runtime_error("Expected one certificate filename.");
  std::ifstream stream(argv[1]);
  unsigned log_floor, length;
  Weight scale;
  if (!(stream >> log_floor >> scale >> length) || scale != unit ||
      log_floor != 693147 || length != 2262)
    throw std::runtime_error("Invalid certificate header.");
  std::vector<Law> floor_laws, ceil_laws;
  for (unsigned i = 0; i < length; ++i) {
    floor_laws.push_back(read_law(stream));
    ceil_laws.push_back(read_law(stream));
  }
  std::vector<Weight> distribution;
  const auto lower = propagate(floor_laws, log_floor + 1, distribution);
  propagate(ceil_laws, log_floor + 1, distribution);
  Weight nonabundant_lower = 0;
  for (unsigned i = 0; i <= log_floor; ++i) {
    Weight tail_success;
    if (!(stream >> tail_success) || tail_success > unit)
      throw std::runtime_error("Invalid tail weight.");
    nonabundant_lower += lower_product(distribution[log_floor-i], tail_success);
  }
  const Weight upper = unit - nonabundant_lower;
  std::cout << lower << ' ' << upper << ' ' << unit << '\n';
  std::cout << std::setprecision(14) << double(lower)/unit << ' ' << double(upper)/unit << '\n';
  if (Product(lower)*1000 < Product(unit)*507 || Product(upper)*1000 >= Product(unit)*508)
    throw std::runtime_error("The two numerical bounds do not certify the proposed range.");
}
