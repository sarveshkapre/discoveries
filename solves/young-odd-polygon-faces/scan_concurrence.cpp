#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using Integer = std::int64_t;
using Chord = std::pair<int, int>;

struct Field {
    Integer prime;

    Integer normalize(Integer value) const {
        value %= prime;
        return value < 0 ? value + prime : value;
    }

    Integer pow(Integer base, Integer exponent) const {
        Integer result = 1;
        for (; exponent > 0; exponent /= 2) {
            if (exponent % 2 != 0) result = result * base % prime;
            base = base * base % prime;
        }
        return result;
    }
};

using Point = std::pair<Integer, Integer>;

struct Geometry {
    Field field;
    std::vector<Point> boundary;

    Integer parameter(int target, Chord other) const {
        const auto [cx, cy] = boundary[2 * other.first];
        const auto [dx, dy] = boundary[2 * other.second + 1];
        const Integer start = field.normalize((dx - cx) * (boundary[0].second - cy)
                                              - (dy - cy) * (boundary[0].first - cx));
        const Integer end = field.normalize((dx - cx) * (boundary[2 * target + 1].second - cy)
                                            - (dy - cy) * (boundary[2 * target + 1].first - cx));
        if (start == end) return -1;
        return start * field.pow(field.normalize(start - end), field.prime - 2) % field.prime;
    }
};

bool is_prime(Integer candidate) {
    if (candidate % 2 == 0) return candidate == 2;
    for (Integer divisor = 3; divisor * divisor <= candidate; divisor += 2) {
        if (candidate % divisor == 0) return false;
    }
    return candidate >= 2;
}

Geometry make_geometry(int order, Integer first_multiplier) {
    Integer multiplier = first_multiplier;
    while (!is_prime(multiplier * order + 1)) ++multiplier;
    const Field field{multiplier * order + 1};
    std::vector<int> factors;
    int remaining = order;
    for (int divisor = 2; divisor <= remaining; ++divisor) {
        if (remaining % divisor == 0) factors.push_back(divisor);
        while (remaining % divisor == 0) remaining /= divisor;
    }
    Integer root = 1;
    for (Integer generator = 2; root == 1; ++generator) {
        const Integer trial = field.pow(generator, multiplier);
        if (std::all_of(factors.begin(), factors.end(),
            [&](int factor) { return field.pow(trial, order / factor) != 1; })) root = trial;
    }
    std::vector<Point> boundary(2 * order);
    const Integer inverse = field.pow(root, order - 1);
    const Integer half = (field.prime + 1) / 2;
    Integer forward = 1;
    Integer backward = 1;
    for (int vertex = 0; vertex < order; ++vertex) {
        boundary[2 * vertex] = {forward, backward};
        forward = forward * root % field.prime;
        backward = backward * inverse % field.prime;
    }
    for (int side = 0; side < order; ++side) {
        const auto [x, y] = boundary[2 * side];
        const auto [u, v] = boundary[2 * ((side + 1) % order)];
        boundary[2 * side + 1] = {(x + u) * half % field.prime, (y + v) * half % field.prime};
    }
    return {field, std::move(boundary)};
}

int circular(int i, int order) {
    return (i % order + order) % order;
}

bool axis(Chord chord, int order) {
    return chord.second == (chord.first + order / 2) % order;
}

bool ordinary(std::array<Chord, 3> chords, int order) {
    if (std::all_of(chords.begin(), chords.end(), [&](Chord chord) { return axis(chord, order); })) {
        return true;
    }
    for (int i = 0; i < 3; ++i) {
        if (!axis(chords[i], order)) continue;
        const int center = 2 * chords[i].first;
        const auto [v, m] = chords[(i + 1) % 3];
        const Chord reflected{circular(center - v, order), circular(center - m - 1, order)};
        if (reflected == chords[(i + 2) % 3]) return true;
    }
    return false;
}

bool find_candidate(int order) {
    const Geometry first = make_geometry(order, 1000000000 / order);
    const Geometry second = make_geometry(order, 1200000000 / order);
    for (int target = 1; target < order - 1; ++target) {
        std::map<Integer, std::vector<Chord>> seen;
        const int target_index = 2 * target + 1;
        for (int vertex = 1; vertex < order; ++vertex) {
            for (int side = 0; side < order; ++side) {
                if (side == vertex || (side + 1) % order == vertex || side == target) continue;
                if ((2 * vertex < target_index) == (2 * side + 1 < target_index)) continue;
                const Chord chord{vertex, side};
                const Integer first_value = first.parameter(target, chord);
                if (first_value < 0) continue;
                auto &past = seen[first_value];
                for (const Chord other : past) {
                    if (ordinary({Chord{0, target}, chord, other}, order)) continue;
                    const Integer second_value = second.parameter(target, chord);
                    if (second_value < 0 || second_value != second.parameter(target, other)) continue;
                    std::cout << "candidate " << order << ": (0," << target << "), ("
                              << chord.first << ',' << chord.second << "), ("
                              << other.first << ',' << other.second << ")\n";
                    return true;
                }
                past.push_back(chord);
            }
        }
    }
    return false;
}

int main(int argc, const char *const *argv) {
    const int maximum = argc > 1 ? std::atoi(argv[1]) : 101;
    for (int order = 3; order <= maximum; order += 2) {
        if (find_candidate(order)) return 0;
        std::cout << order << " no extra concurrence candidate" << std::endl;
    }
}
