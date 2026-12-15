// Search for 15-by-10 nonnegative integer matrices with specified column sums
// and pairwise dot products. Each row gives the point-layer counts of a block.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int,10>;
using Matrix = std::array<Row,15>;

struct Factor {
    Row sum{};
    std::array<Row,10> gram{},difference{};
    Matrix matrix{};
    std::array<int,15> rowSum{};
    std::mt19937 random;
    int best=1000;
    Matrix saved{};
    explicit Factor(unsigned seed) : random(seed) {}
    int pick(int n) { return std::uniform_int_distribution<int>(0,n-1)(random); }

    void initialize() {
        for (int c=0;c<10;++c) {
            std::array<int,15> column{};
            if(sum[c]<0 || sum[c]>30 || gram[c][c]<0 || gram[c][c]>60)throw std::logic_error("column bounds");
            int two=(gram[c][c]-sum[c])/2,one=sum[c]-2*two;
            if(two<0||one<0||one+two>15) throw std::logic_error("bad column counts");
            std::fill_n(column.begin(),two,2);
            std::fill_n(column.begin()+two,one,1);
            std::shuffle(column.begin(),column.end(),random);
            for (int r=0;r<15;++r) matrix[r][c]=column[r];
        }
    }
    int recount() {
        int score=0;
        for(int i=0;i<10;++i)for(int j=0;j<i;++j) {
            int dot=0;for(const Row &r:matrix)dot+=r[i]*r[j];
            difference[i][j]=difference[j][i]=dot-gram[i][j];
            score+=std::abs(dot-gram[i][j]);
        }
        for(int r=0;r<15;++r){
            rowSum[r]=0;for(int x:matrix[r])rowSum[r]+=x;
            score+=std::abs(rowSum[r]-6);
        }
        return score;
    }
    void swap(int c,int i,int j){
        int d=matrix[j][c]-matrix[i][c];
        for(int k=0;k<10;++k) if(k!=c){
            difference[c][k]+=d*(matrix[i][k]-matrix[j][k]);
            difference[k][c]=difference[c][k];
        }
        rowSum[i]+=d;rowSum[j]-=d;
        std::swap(matrix[i][c],matrix[j][c]);
    }
    int search(int steps,int index,int limit,std::ofstream &output) {
        initialize();
        int score=recount(), stale=0, tabu[10][15][15]{};
        std::set<Matrix> solutions;
        for(int step=1;step<=steps;++step) {
            if(score<best){best=score;saved=matrix;stale=step;}
            if(!score) {
                Matrix canonical=matrix;
                std::sort(canonical.begin(),canonical.end());
                if(solutions.insert(canonical).second){
                    if(recount()!=0)throw std::logic_error("invalid Gram factor");
                    output<<index;for(const Row &r:canonical)for(int x:r)output<<' '<<x;
                    output<<std::endl;
                    if(int(solutions.size())==limit)return solutions.size();
                }
                for(int k=0;k<6;++k)swap(pick(10),pick(15),pick(15));
                score=recount();
            }
            if(step-stale>700){
                if(pick(3)==0)initialize();
                else {matrix=saved;for(int k=0;k<8;++k){int c=pick(10);std::swap(matrix[pick(15)][c],matrix[pick(15)][c]);}}
                score=recount();stale=step;
            }
            int sel=-1,ri=-1,rj=-1,delta=10000,ties=0;
            for(int c=0;c<10;++c)for(int i=0;i<15;++i)for(int j=0;j<i;++j){
                int d=matrix[j][c]-matrix[i][c];if(!d)continue;
                int v=std::abs(rowSum[i]+d-6)-std::abs(rowSum[i]-6)+
                      std::abs(rowSum[j]-d-6)-std::abs(rowSum[j]-6);
                for(int k=0;k<10;++k)if(k!=c){
                    int a=difference[c][k],change=d*(matrix[i][k]-matrix[j][k]);
                    v+=std::abs(a+change)-std::abs(a);
                }
                if(v>delta || (tabu[c][i][j]>step && score+v>=best))continue;
                if(v<delta){delta=v;ties=0;}
                if(pick(++ties)==0){sel=c;ri=i;rj=j;}
            }
            if(sel<0){initialize();score=recount();continue;}
            swap(sel,ri,rj);tabu[sel][ri][rj]=step+5+pick(11);score+=delta;
        }
        return solutions.size();
    }
};

int main(int argc,char **argv){
    if(argc!=7)return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[6]);
    int stop=std::stoi(argv[2]),steps=std::stoi(argv[3]),limit=std::stoi(argv[4]);
    unsigned seed=std::stoul(argv[5]);
    for(int i=1;i<=stop;++i){
        Factor f(seed+i);
        for(int &x:f.sum)if(!(in>>x)||x<0||x>60)return 2;
        for(auto &row:f.gram)for(int &x:row)if(!(in>>x)||x<0||x>60)return 2;
        int solutions=f.search(steps,i,limit,out);
        std::cout<<i<<" best "<<f.best<<" factors "<<solutions<<std::endl;
    }
}
