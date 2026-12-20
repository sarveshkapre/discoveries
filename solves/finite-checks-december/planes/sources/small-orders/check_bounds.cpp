// Compare the singleton estimates with exact optima on every labeled 3-by-4 host.
// Independently check the geometry of positive double and triple types on up to six neighbors.
#define SMALL_ORDER_LIBRARY
#include "bound.cpp"

int bits(int mask) { return popcount(unsigned(mask)); }

bool squareFree(int graph, int rows, int cols) {
    const int allColumns=(1<<cols)-1;
    for(int i=0;i<rows;++i) for(int j=0;j<i;++j) {
        int common=(graph>>(i*cols)) & (graph>>(j*cols)) & allColumns;
        if(bits(common)>1)return false;
    }
    return true;
}

int main() {
    init();
    array<int,4096> optimum{};
    for(int mask=0;mask<4096;++mask) {
        if(squareFree(mask,3,4)) optimum[mask]=bits(mask);
        else for(int x=mask;x;x&=x-1)
            optimum[mask]=max(optimum[mask],optimum[mask^(x&-x)]);
    }
    unsigned tests=0;
    for(int mask=0;mask<4096;++mask) {
        Matrix h;
        for(int r=0;r<3;++r)h.push_back((mask>>(4*r))&15);
        vector<int> rowDegrees, colDegrees;
        for(Word row:h)rowDegrees.push_back(popcount(row));
        for(int c=0;c<4;++c) {
            int degree=0;
            for(Word row:h)degree+=(row>>c)&1;
            colDegrees.push_back(degree);
        }
        sort(rowDegrees.begin(),rowDegrees.end());
        sort(colDegrees.begin(),colDegrees.end());
        Residual coarse(rowDegrees,colDegrees);
        auto one=profile(h,4,3), two=profile(h,4,2);
        for(int rs=0;rs<8;++rs)for(int cs=0;cs<16;++cs) {
            int kept=0;
            for(int r=0;r<3;++r)if(rs&(1<<r))kept|=cs<<(4*r);
            int sub=mask&kept, cells=bits(sub), score=2*optimum[sub]-cells;
            int i=bits(rs),j=bits(cs);
            if(max({coarse.lower[i][j],one.low[i][j],two.low[i][j]})>cells ||
               min({coarse.single[i][j],one.upper[i][j],two.upper[i][j]})<score)
                throw logic_error("singleton bound excludes an actual board");
            ++tests;
        }
    }
    cout<<"Singleton controls: "<<tests<<" restricted boards over all 4096 labeled 3-by-4 masks.\n";
    int eligible=0;
    for(int copies:{2,3})for(int cols=1;cols<=6;++cols) {
        const int mask=(1<<cols)-1;
        for(int g=0;g<(1<<(copies*cols));++g) {
            if(!squareFree(g,copies,cols))continue;
            bool positive=true;
            for(int r=0;r<copies;++r)
                if(2*bits((g>>(cols*r))&mask)<=cols)positive=false;
            int score=2*bits(g)-copies*cols;
            if(score>copies)throw logic_error("type erasure estimate fails");
            if(copies!=3 || !positive || cols==1)continue;
            if(cols!=3)throw logic_error("positive triple neighborhood has wrong size");
            for(int c=0;c<3;++c){
                int col=((g>>c)&1)+((g>>(3+c))&1)+((g>>(6+c))&1);
                if(col!=2)throw logic_error("positive triple is not a triangle");
            }
            ++eligible;
        }
    }
    if(eligible!=6)return 1;
    cout<<"Twin controls: all square-free double and triple boards on 1–6 neighbors; "
        <<eligible<<" labeled positive triangles with at least two neighbors.\n";
    return 0;
}
