// Exercise the direct dual test independently of the multiset search.
#define main census_entry
#include "census.cpp"
#undef main

int main() {
    using namespace quotient;
    // Six of the reduced points requiring the direct check.
    require(opposite(8,{7,13,22,41,82,99,136,144,224},{2,2,1,2,2,1,1,3,5},1));
    require(opposite(8,{7,11,21,40,48,74,148,224},{1,2,2,2,2,3,1,1,5},1));
    require(opposite(7,{5,11,12,19,36,49,66,72},{1,1,2,1,1,1,2,3},1));
    require(opposite(9,{7,11,21,38,52,73,81,138,162,260,328,392},{2,2,3,1,1,1,2,2,2,5},1));
    require(opposite(9,{29,30,69,70,97,98,137,161,274,290,416},{2,2,1,1,1,1,2,2,2,5},1));
    require(opposite(9,{37,41,56,70,82,88,135,280,384},{1,1,1,1,1,3,3,2,3,5},1));
    // The clutter of all pairs has fractional cover 1/2. A transversal
    // has at least five vertices, so neither proposed average suffices.
    Family edges;
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)edges.push_back(bit(i)|bit(j));
    Point half{1,1,1,1,1,1,2};
    require(fractional(6,edges)==std::set<Point>{half});
    for (int mode:{1,2}) {
        require(!opposite(6,edges,half,mode));
        require(!Census::certify(6,edges,half,mode));
    }
    require(solution({3,3}).empty());
    require(solution({3,5,6})==Point{1,1,1,2});
    cout<<"Six exact fallbacks passed. Both invalid bounds failed both methods. Active-row tests passed.\n";
}
