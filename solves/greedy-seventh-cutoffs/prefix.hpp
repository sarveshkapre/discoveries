#pragma once

#include <array>
#include <fstream>
#include <string>

using Int = long long;
using Weights = std::array<Int, 6>;

inline Int floor_div(Int value, Int divisor) {
  return value / divisor - (value % divisor < 0);
}

inline Int ceil_div(Int value, Int divisor) {
  return -floor_div(-value, divisor);
}

using AffineDigits = std::array<std::array<Int,10>,30>;

template <class Weight = Int>
std::array<Weight, 6> prefix(Int h, const AffineDigits &digits) {
  static constexpr Int initial[] = {6,30,124,368,926,2214,4181,8043,13818,23614};
  static constexpr Int quartic[6][4] = {{0,0,0,1},{0,1,0,2},{1,1,0,1},
                                        {2,0,1,3},{3,0,1,2},{3,1,1,5}};
  const Int n=h/30, r=h%30, k=r/6;
  const auto *offset=quartic[h%6];
  const Weight a=h+1, c=h*a+1, m=(h+1)/2;
  const Weight d=m*c+m*a+(h%2 ? -m : m+1);
  const Int q=20*n+4*k+offset[0], v=5*n+k+offset[1], u=5*n+k+offset[2];
  const Int j=(h%2 ? 25*n+5*k : 5*n+k)+offset[3];
  const Weight g=h==4 ? 153 : q*d+v*c+u*a+j;
  const std::array<Weight,5> old{g,d,c,a,1};
  Weight last=0;
  for (size_t i=0; i<old.size(); ++i) last+=old[i]*(n*digits[r][i]+digits[r][i+5]);
  if (h<11) last=initial[h-1];
  return {1,a,c,d,g,last};
}

inline bool read_digits(const std::string &path, AffineDigits &digits) {
  std::ifstream table(path);
  std::string header;
  std::getline(table, header);
  std::getline(table, header);
  for (size_t row = 0; row < digits.size(); ++row) {
    size_t id = 0;
    if (!(table >> id) || id != row) return false;
    for (auto &entry : digits[row]) {
      if (!(table >> entry)) return false;
    }
  }
  return true;
}
