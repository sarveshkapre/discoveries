// Check one regenerated prime table by walking the Stern-Brocot tree.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct Rule {
    int prime;
    std::vector<unsigned char> excludes;
    std::size_t count;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream file(argv[1]);
    if (!file) return 2;
    std::vector<Rule> rules;
    std::string line;
    while (std::getline(file, line)) {
        if (line.find('[') == std::string::npos) continue;
        for (auto& ch : line) if (ch=='[' || ch==']' || ch==',') ch=' ';
        std::istringstream input(line);
        int p,k;
        if (!(input >> p) || p<2 || p>500) return 2;
        Rule rule{p,std::vector<unsigned char>(p*p,0),0};
        while (input >> k) {
            if (k<0 || k>=p) return 2;
            ++rule.count;
            for (int q=1;q<p;++q) rule.excludes[q*p+(q*k)%p]=1;
        }
        rules.push_back(std::move(rule));
    }
    std::sort(rules.begin(),rules.end(),[](const Rule& a,const Rule& b) {
        return a.count*b.prime>b.count*a.prime;
    });
    std::int64_t total=0;
    std::set<std::pair<int,int>> left;
    auto visit=[&](int a,int q) {
        ++total;
        for (const auto& rule:rules) {
            int p=rule.prime, rem=a%p;
            if (rem<0) rem+=p;
            if (rule.excludes[(q%p)*p+rem]) return;
        }
        left.emplace(a,q);
    };
    struct Interval {int a,b,c,d;};
    std::vector<Interval> stack{{0,1,1,1}};
    visit(1,1); visit(-1,1);
    while (!stack.empty()) {
        auto [a,b,c,d]=stack.back();
        stack.pop_back();
        int num=a+c,den=b+d;
        if (den>10000) continue;
        visit(den,num); visit(-den,num);
        stack.push_back({a,b,num,den});
        stack.push_back({num,den,c,d});
    }
    const std::set<std::pair<int,int>> expected{
        {-1,1},{-2,1},{-3,1},{1,1},{2,1},{3,1},{4,1},{5,1},{6,1},
        {-3,2},{3,2},{5,2},{4,3},{5,3},{6,5}
    };
    std::cout << rules.size() << " primes, " << total << " ratios, "
              << left.size() << " exceptions\n";
    return (total==60794972 && left==expected) ? 0 : 1;
}
