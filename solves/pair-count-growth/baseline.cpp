// In A399995 each unordered pair of positions is counted once, even if its values coincide.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

int main() {
    constexpr int count = 40000;
    std::vector<int> terms{0};
    std::vector<std::int64_t> frequency(1, 1);
    std::vector<int> last_output;
    int comparisons = 0;
    while (static_cast<int>(terms.size()) < count) {
        const int target = terms.back();
        std::int64_t pairs = 0;
        for (int a = 0; 2*a <= target; ++a) {
            const int b = target - a;
            pairs += (a == b) ? frequency[a]*(frequency[a]-1)/2 : frequency[a]*frequency[b];
        }
        if (terms.size() <= 120) {
            int direct = 0;
            for (size_t i = 0; i < terms.size(); ++i)
                for (size_t j = i+1; j < terms.size(); ++j)
                    direct += (terms[i]+terms[j] == target);
            if (pairs != direct) throw std::logic_error("Direct count mismatch");
        }
        if (pairs > 1000000) throw std::range_error("Replay exceeded the tested range");
        if (static_cast<int>(last_output.size()) <= target) last_output.resize(target+1, -1);
        if (target>0 && last_output[target]>=0) {
            if (pairs < last_output[target]+2) throw std::logic_error("Repeated predecessor bound");
            ++comparisons;
        }
        last_output[target]=static_cast<int>(pairs);
        terms.push_back(static_cast<int>(pairs));
        if (pairs>=static_cast<std::int64_t>(frequency.size())) frequency.resize(pairs+1);
        ++frequency[pairs];
    }
    if (frequency[5] || frequency[9]) throw std::logic_error("Unexpected 5 or 9");
    std::cout << "A399995 prefix";
    for (int i=0;i<120;++i) std::cout << ' ' << terms[i];
    std::cout << "\n40000 terms, 120 direct pair-count comparisons; frequencies at 5 and 9 both zero; "
              << comparisons << " repeated positive predecessors; maximum " << *std::max_element(terms.begin(),terms.end()) << '\n';
}
