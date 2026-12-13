// Independent enclosure via incoming convolution. No floating-point operations.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
#include <algorithm>

using Int = __uint128_t;
using Word = std::uint64_t;
constexpr Word unit = Word(1) << 60;
using Table = std::map<int, Word>;
using Moves = std::vector<std::pair<int, Word>>;

void insist(bool test) {
    if (!test) throw std::runtime_error("failed check");
}

Word scaled_root(unsigned p) {
    // floor(2^24 sqrt(p)), using binary search.
    Word a = 0, b = Word(1) << 38;
    Int n = Int(p) << 48;
    while (b-a > 1) {
        Word m = (a+b)/2;
        if (Int(m)*m <= n) a=m;
        else b=m;
    }
    insist(Int(a)*a <= n && Int(b)*b > n);
    return a;
}

struct Recurrence {
    std::vector<Word> bin;
    int depth;
    Word remaining = unit;
    Word crossed = 0;
    Word retired = 0;
    explicit Recurrence(int t) : bin(t+1), depth(t) { bin[t]=unit; }

    void advance(const Moves &moves, int threshold) {
        Word total = 0;
        for (auto [distance, weight] : moves) {
            insist(distance>=0 && weight<=unit-total);
            total += weight;
        }
        Int entering = Int(total)*remaining;
        Word here = 0;
        for (int to=0; to<=depth; ++to) {
            // All sources have index at least 'to'. They are still intact.
            Int acc=0;
            for (auto [distance,weight] : moves) {
                if (to+distance>depth) break;
                acc+=Int(bin[to+distance])*weight;
            }
            insist(acc<=entering);
            entering-=acc;
            Word profit = acc/unit;
            if (to>=threshold) retired += profit;
            else {
                bin[to] = profit;
                here += profit;
            }
        }
        crossed += entering/unit;
        remaining = here;
        depth=std::min(depth,threshold-1);
        insist(remaining+retired+crossed<=unit);
    }
    Word below() const {
        Word result = retired - ((retired + (Word(1)<<32)-1)>>32);
        for (int w=1; w<=depth; ++w) {
            const Int exp_den = Int(1) << (4*std::min(20,w));
            const Int m = bin[w];
            const Word loss1 = (m + 3*w-1) / (3*w);
            const Word loss2 = (243*m + exp_den-1) / exp_den;
            result += bin[w] - std::min(loss1,loss2);
        }
        insist(result <= unit-crossed);
        return result;
    }
};

int main(int argc, char **argv) {
    insist(argc==2);
    std::ifstream input(argv[1]);
    int L,B;
    insist(bool(input>>L>>B) && L>=300000 && L<=90000000 && L%30==0 && 0<B && B<L);
    // Store only odd candidates and treat 2 separately.
    std::vector<bool> free(L/2+1,true);
    int primes=0;
    Recurrence down(B), up(B);
    Moves moves(2);
    for (int p=2; p<=L; p+=p==2 ? 1 : 2) {
        if (!free[p/2]) continue;
        if (p!=2 && p<=L/p)
            for (int k=p*p; k<=L; k+=2*p) free[k/2]=false;
        ++primes;
        int cut = 1+(20*L-1)/p;
        if (p<=10000) {
            int t,n;
            insist(bool(input>>t>>n) && t==p && n>=1 && n<=110);
            Table small[2];
            Word rem=unit;
            for (int k=0; k<n; ++k) {
                Word m;
                int l,u;
                insist(bool(input>>m>>l>>u) && l>=0 && l<=u && u<=L && m<=rem);
                rem-=m;
                small[0][l]+=m;
                small[1][u]+=m;
            }
            down.advance(Moves(small[0].begin(),small[0].end()),cut);
            up.advance(Moves(small[1].begin(),small[1].end()),cut);
        } else {
            Word r=scaled_root(p);
            // Nonzero probability decreases as sqrt(p) increases.
            const Word a = Word(1)<<24;
            Int denom = Int(p)*r+a;
            Word nonzero = Int(unit)*(r+1+a)/(denom+p);
            Word zero = unit-(Int(unit)*(r+a)+denom-1)/denom;
            moves[0]={0,zero};
            moves[1]={L/p,nonzero};
            down.advance(moves,cut);
            moves[1].first=1+(L-1)/(p-1);
            up.advance(moves,cut);
        }
    }
    input>>std::ws;
    insist(input.eof() && up.depth>=0 && up.depth<=39 && down.crossed<=unit-up.below());
    std::cout<<L<<" "<<B<<" "<<primes<<" "<<down.crossed<<" "
             <<unit-up.below()<<" "<<unit<<"\n";
}
