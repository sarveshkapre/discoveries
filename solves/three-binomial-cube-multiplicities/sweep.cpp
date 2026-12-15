// Sweep both signed triangles of connected gap ratios with 64 candidates per word.
// Compile as C++17. No files are written. The two inputs are the standard output
// of height.py with "first" and "second". Use audit_tables.py before this sweep.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using word = std::uint64_t;
using Ratio = std::pair<int,int>;

struct Prime {
    int p;
    std::vector<unsigned char> removed;
    std::vector<word> periodic;
    int count;
};

void ensure(bool test, const std::string& message) {
    if (!test) throw std::runtime_error(message);
}

std::vector<Prime> read_tables(const char *name, int lo, int hi) {
    std::ifstream file(name);
    ensure(file.good(), "unreadable table");
    std::vector<Prime> tables;
    std::string line;
    std::set<int> seen;
    while (std::getline(file,line)) {
        if (line.empty() || line == "60794972 signed reduced ratios; 15 exceptional ratios") continue;
        ensure(line.find('[') != std::string::npos && line.back() == ']', "table row");
        for (char& ch : line) if (ch == '[' || ch == ']' || ch == ',') ch = ' ';
        std::istringstream row(line);
        int p,r;
        ensure(bool(row >> p) && lo <= p && p <= hi && seen.insert(p).second, "prime");
        for (int k=2;k*k<=p;++k) ensure(p%k != 0, "composite modulus");
        Prime t{p,std::vector<unsigned char>(p*p,0),{},0};
        int previous = -1;
        while (row >> r) {
            ensure(previous < r && r < p, "residue");
            previous = r;
            ++t.count;
            // Congruence x/y = r. A denominator divisible by p never excludes.
            for (int y=1;y<p;++y) t.removed[((y*r)%p)*p+y] = 1;
        }
        ensure(row.eof() && t.count > 0, "residue list");
        tables.push_back(std::move(t));
    }
    return tables;
}

// With fixed numerator N, bit j of word k tests denominator 1+64*k+j.
// With fixed denominator Q, bit j tests numerator Q+64*k+j.
// The sign is absorbed into the fixed coordinate, so only positive
// variable coordinates are needed. Prime p contributes a period of p words.
void prepare(Prime& t, bool transposed) {
    int p=t.p;
    t.periodic.assign(p*p,0);
    for (int fixed=0;fixed<p;++fixed) {
        // Use residues 0,64,128,... for the start. The row offset is applied later.
        for (int k=0;k<p;++k) {
            word w=0;
            for (int j=0;j<64;++j) {
                int v=(64*k+j)%p;
                int idx=transposed ? v*p+fixed : fixed*p+v;
                if (!t.removed[idx]) w |= word(1)<<j;
            }
            t.periodic[fixed*p+k]=w;
        }
    }
}

std::set<Ratio> sweep(std::vector<Prime>& tables, int H, bool transposed, int rounds) {
    ensure(rounds > 0 && rounds <= int(tables.size()), "rounds");
    std::sort(tables.begin(),tables.end(),[=](const Prime& a,const Prime& b){
        if (transposed) return a.p > b.p;
        return a.count*b.p>b.count*a.p;
    });
    std::vector<std::vector<int>> phase;
    for (int j=0;j<rounds;++j) {
        prepare(tables[j],transposed);
        int p=tables[j].p;
        phase.emplace_back(p);
        for (int i=0;i<p;++i) phase.back()[(64*i)%p]=i;
    }
    std::vector<word> left((H+63)/64);
    std::set<Ratio> survivors;
    std::uint64_t total=0, passed=0;
    for (int k=1;k<=H;++k) for (int sign : {-1,1}) {
        const int start=transposed?k:1;
        const int length=transposed?H-k+1:k;
        const int size=(length+63)/64;
        total+=length;
        std::fill_n(left.begin(),size,~word(0));
        for (int j=0;j<rounds;++j) {
            const auto& t=tables[j];
            const int p=t.p;
            const int fixed=((sign*k)%p+p)%p;
            const word *row=t.periodic.data()+fixed*p;
            int offset=phase[j][start%p];
            for (int idx=0;idx<size;) {
                const int run=std::min(size-idx,p-offset);
                for (int i=0;i<run;++i) left[idx+i]&=row[offset+i];
                idx+=run;
                offset=0;
            }
        }
        if (length%64) left[size-1]&=(word(1)<<(length%64))-1;
        for (int i=0;i<size;++i) {
            word w=left[i];
            while (w) {
                int z=start+64*i+__builtin_ctzll(w);
                w&=w-1;
                int n=sign*(transposed?z:k), q=transposed?k:z;
                bool hit=false;
                for (int j=rounds;j<int(tables.size());++j) {
                    const auto& t=tables[j];
                    const int p=t.p;
                    int a=n%p;
                    if (a<0) a+=p;
                    if (t.removed[a*p+(q%p)]) {hit=true;break;}
                }
                if (!hit) {
                    ++passed;
                    if (std::gcd(n,q)==1) survivors.emplace(n,q);
                }
            }
        }
    }
    ensure(total==std::uint64_t(H)*(H+1), "triangle count");
    std::cout << "height " << H << ", " << (transposed?"fixed denominator":"fixed numerator")
              << ", " << rounds << " packed primes, " << tables.size() << " total primes\n"
              << total << " signed pairs including nonreduced multiples, " << passed
              << " unremoved before reduction, " << survivors.size() << " coprime survivors\n";
    return survivors;
}

int main(int argc, char **argv) {
    if (argc!=5) {
        std::cerr << "usage: sweep first.txt second.txt HEIGHT numerator|denominator\n";
        return 2;
    }
    int H=std::stoi(argv[3]);
    ensure(6<=H && H<=2000000,"height");
    std::string mode=argv[4];
    ensure(mode=="numerator" || mode=="denominator", "mode");
    const bool transposed=(mode=="denominator");
    auto rules=read_tables(argv[1],191,317);
    auto second=read_tables(argv[2],331,443);
    ensure(rules.size()==24 && second.size()==20, "table sizes");
    for (auto& t:second) rules.push_back(std::move(t));
    const std::set<Ratio> expected{{-1,1},{-2,1},{-3,1},{1,1},{2,1},{3,1},{4,1},{5,1},{6,1},
                                 {-3,2},{3,2},{5,2},{4,3},{5,3},{6,5}};
    auto residual=sweep(rules,H,transposed,transposed?8:7);
    for (auto [a,b]:residual) std::cout<<a<<"/"<<b<<" ";
    std::cout<<"\n";
    ensure(residual==expected,"check residuals");
}
