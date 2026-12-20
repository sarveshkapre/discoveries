// Check every residual bound in the inventory. All operations are integer operations.
#define SMALL_ORDER_LIBRARY
#include "../bound.cpp"
#include <sstream>

struct Plane {
    int degree, size;
    int incidences[82][82]{};

    explicit Plane(int q):degree(q+1),size(q*q+q+1) {
        for(int a=0;a<=min(size,81);++a)for(int b=0;b<=min(size,81);++b){
            for(int hits=0;hits<=min({a*b,degree*a,degree*b});++hits){
                int outsideLines=degree*a-hits,outsidePoints=degree*b-hits;
                if(outsideLines>a*(size-b)||outsidePoints>b*(size-a))continue;
                if(balancedPairs(b,hits)+balancedPairs(size-b,outsideLines)>a*(a-1)/2)continue;
                if(balancedPairs(a,hits)+balancedPairs(size-a,outsidePoints)>b*(b-1)/2)continue;
                incidences[a][b]=hits;
            }
        }
    }
};

struct Groups {
    int types, multiple, triple;
    int single()const{return types-multiple;}
    int twice()const{return multiple-triple;}
    int vertices()const{return types+multiple+triple;}
};
struct Projection {array<int,3> layer; int cost;};
array<Projection,5> projections(Groups g){
    const int r=g.types,m=g.multiple,t=g.triple;
    return {Projection{{r,m,t},0},Projection{{r,m,0},t},Projection{{r,0,0},m+t},
            Projection{{r-m,0,0},2*m+t},Projection{{r-t,m-t,0},3*t}};
}
bool projectionBound(const Residual& h,const Plane& p,Groups rows,Groups cols,int cap) {
    for(auto x:projections(rows))for(auto y:projections(cols)){
        int marks=0;
        for(int a:x.layer)for(int b:y.layer)marks+=h.lower[a][b];
        int points=x.layer[0]+x.layer[1]+x.layer[2],lines=y.layer[0]+y.layer[1]+y.layer[2];
        int hits=p.incidences[points][lines];
        if(x.cost+y.cost+min(hits,2*hits-marks)<=cap)return true;
    }
    return false;
}
bool triangleBound(const Residual& h,Groups x,Groups y,int cap) {
    auto& l=h.lower;int u=x.triple,v=y.triple;
    if(l[u][y.types]+l[u][y.multiple]+l[u][v]>3*u ||
       l[x.types][v]+l[x.multiple][v]+l[u][v]>3*v)return true;
    for(int paired=l[u][v];paired<=min(u,v);++paired){
        if(l[paired][y.types-paired] || l[x.types-paired][paired] || l[paired][paired]>paired)continue;
        bool certified=false;
        for(int i=0;!certified && i<=x.twice();++i)for(int j=0;j<=y.twice();++j){
            int charge=2*(x.twice()+y.twice())-i-j+3*paired;
            if(charge+h.single[x.single()+u-paired+i][y.single()+v-paired+j]<=cap){
                certified=true;break;
            }
        }
        if(!certified)return false;
    }
    return true;
}
bool covers(const Residual& h,const Plane& plane,int cap,int freeRows,int freeCols) {
    const int d=plane.degree;
    for(int r=0;r<=int(h.row.size());++r)for(int s=0;s<=int(h.col.size());++s)
    for(int m=0;m<=min(r,freeRows);++m)for(int n=0;n<=min(s,freeCols);++n){
        int i=r-m,j=s-n;
        if(min({3*m+d*i,3*n+d*j,3*(m+n)+h.single[i][j],2*(m+n)+h.single[r][s],
            2*m+3*n+h.single[r][j],3*m+2*n+h.single[i][s]})<=cap)continue;
        for(int u=0;u<=m;++u)for(int v=0;v<=n;++v){
            Groups x{r,m,u},y{s,n,v};
            if(x.vertices()>plane.size || y.vertices()>plane.size)continue;
            if(triangleBound(h,x,y,cap) || projectionBound(h,plane,x,y,cap))continue;
            return false;
        }
    }
    return true;
}
// Reorder before partitioning rows. Each ordering separately gives valid bounds.
void strengthen(Residual& bounds,Matrix matrix,int order){
    for(int side=0;side<2;++side){
        matrix=transpose(transpose(matrix));
        int b=transpose(matrix).size();
        if(order==0)sort(matrix.begin(),matrix.end());
        else stable_sort(matrix.begin(),matrix.end(),[](Word x,Word y){return popcount(x)<popcount(y);});
        auto grid=profile(matrix,b,matrix.size()<=16?int(matrix.size()):13);
        for(int i=0;i<=int(matrix.size());++i)for(int j=0;j<=b;++j){
            int x=side?j:i,y=side?i:j;
            bounds.lower[x][y]=max(bounds.lower[x][y],grid.low[i][j]);
            bounds.single[x][y]=min({bounds.single[x][y],grid.upper[i][j],2*z[x][y]-bounds.lower[x][y]});
        }
        matrix=transpose(matrix);
    }
}
#ifndef SEVEN_GEOMETRY_LIBRARY
int main(int argc,char**argv){
    if(argc!=2 && argc!=3)return 2;
    ofstream remaining;
    if(argc==3){remaining.open(argv[2]);if(!remaining)return 2;}
    ifstream f(argv[1]);int q,ceiling,expected;long long all,hard;
    if(!(f>>q>>ceiling>>all>>hard>>expected) || q<4 || q>7 || all!=39917148 || hard<0 || expected<1)return 2;
    init(); Plane plane(q);
    using DegreeKey=tuple<int,int,int,vector<int>,vector<int>>;
    map<DegreeKey,bool> coarse;
    using ProfileKey=tuple<int,int,int,Matrix>;
    map<ProfileKey,bool> fine;
    long long seen=0,unresolved=0;int records=0,extra=0;
    string line;getline(f,line);
    while(getline(f,line)){
        istringstream input(line);int budget,freeR,freeC;long long count;Word value;Matrix h;
        if(!(input>>budget>>freeR>>freeC>>count)||count<=0)return 2;
        while(input>>value){if(!value || value>=(Word(1)<<26))return 2;h.push_back(value);}
        if(!input.eof() || h.empty() || h.size()>26)return 2;
        Matrix dual=transpose(h);
        if(freeR<0 || freeR>int(h.size()) || freeC<0 || freeC>int(dual.size()))return 2;
        ++records;seen+=count;
        vector<int> rows,cols;
        for(Word row:h)rows.push_back(popcount(row));
        for(Word col:dual)cols.push_back(popcount(col));
        sort(rows.begin(),rows.end());sort(cols.begin(),cols.end());
        if(cols<rows){swap(rows,cols);swap(freeR,freeC);h=dual;}
        sort(h.begin(),h.end());
        DegreeKey dk{budget,freeR,freeC,rows,cols};
        if(!coarse.contains(dk)){
            Residual degrees(rows,cols);
            coarse[dk]=covers(degrees,plane,budget,freeR,freeC);
        }
        if(coarse.at(dk))continue;
        ProfileKey key{budget,freeR,freeC,h};
        if(!fine.contains(key)){
            Residual actual(rows,cols);bool pass=false;
            for(int order=0;order<2 && !pass;++order){
                strengthen(actual,h,order);
                pass=covers(actual,plane,budget,freeR,freeC);
                if(order==1)++extra;
            }
            fine[key]=pass;
        }
        if(!fine.at(key)){
            unresolved+=count;
            if(argc==3)remaining<<line<<'\n';
        }
    }
    if(argc==3){remaining.close();if(!remaining)return 2;}
    if(!f.eof() || records!=expected || seen!=hard)return 2;
    cout<<"Order "<<q<<", proposed ceiling "<<ceiling<<": "<<records<<" records; "<<coarse.size()
        <<" degree tests; "<<fine.size()<<" profile tests; "<<extra<<" needed reordered blocks; "
        <<unresolved<<" unresolved frames.\n";
    if(unresolved)return 1;
    cout<<"PASS: every frame has signed score at most "<<ceiling<<".\n";
}
#endif
