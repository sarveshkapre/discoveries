// Enumerate actual oriented center/leaf pairs, testing the residual host at every prefix.
#define main published_host_check
#include "../verify_three.cpp"
#undef main
#include <string>
#include <fstream>
using namespace std;

constexpr int maxSize = 81;
int z[maxSize+1][maxSize+1];
int balancedPairs(int n,int edges){
    if(!n)return 0;
    int a=edges/n,b=edges%n;
    return n*a*(a-1)/2+a*b;
}
void init(){
    for(int p=0;p<=maxSize;++p)for(int l=0;l<=maxSize;++l){
        int lo=0,hi=p*l;
        while(lo<hi){
            int e=(lo+hi+1)/2;
            if(balancedPairs(p,e)<=l*(l-1)/2 && balancedPairs(l,e)<=p*(p-1)/2)lo=e;
            else hi=e-1;
        }
        z[p][l]=lo;
        if(p<=26 && l<=26 && lo>3*(p+l))
            throw logic_error("quick singleton estimate is too small");
    }
}
#include "profile.hpp"

struct Residual{
    vector<int> row,col;
    int lower[27][27]{},single[27][27]{};
    Residual(vector<int> R,vector<int> C):row(R),col(C){
        int a=row.size(),b=col.size();
        for(int j=0;j<=b;++j)for(int i=1;i<=a;++i)
            lower[i][j]=lower[i-1][j]+max(0,row[i-1]-(b-j));
        for(int i=0;i<=a;++i){
            int count=0;
            for(int j=1;j<=b;++j){
                count+=max(0,col[j-1]-(a-i));
                lower[i][j]=max(lower[i][j],count);
                single[i][j]=min(z[i][j],2*z[i][j]-lower[i][j]);
            }
        }
    }
    void refine(Matrix h){
        for(int side=0;side<2;++side){
            h=transpose(transpose(h));
            int b=transpose(h).size();
            sort(h.begin(),h.end());
            auto grid=profile(h,b, h.size()<=16 ? h.size() : 13);
            for(int i=0;i<=int(h.size());++i)for(int j=0;j<=b;++j){
                int x=side?j:i,y=side?i:j;
                lower[x][y]=max(lower[x][y],grid.low[i][j]);
                single[x][y]=min({single[x][y],grid.upper[i][j],2*z[x][y]-lower[x][y]});
            }
            h=transpose(h);
        }
    }
    bool fits(int budget)const{
        int a=row.size(),b=col.size();
        for(int r=0;r<=a;++r)for(int s=0;s<=b;++s)for(int i=0;i<=r;++i)
        for(int j=0;j<=s;++j){
            int m=r-i,n=s-j;
            if(min({3*(m+n)+single[i][j],2*(m+n)+single[r][s],
                    2*m+3*n+single[r][j],3*m+2*n+single[i][s]})<=budget)continue;
            for(int u=0;u<=m;++u)for(int v=0;v<=n;++v){
                // Three twins with strictly positive full scores have at most three neighbors.
                // Counting contacts with occupied types once per physical layer is a lower bound.
                if(lower[u][s]+lower[u][n]+lower[u][v]>3*u ||
                   lower[r][v]+lower[m][v]+lower[u][v]>3*v ||
                   lower[u][v]>min(u,v))continue;
                int collapsedBound=-10000;
                for(int isolated=lower[u][v];isolated<=min(u,v);++isolated){
                    if(lower[isolated][s-isolated] || lower[r-isolated][isolated] ||
                       lower[isolated][isolated]>isolated)continue;
                    int doubleRows=m-u,doubleCols=n-v;
                    int best=10000;
                    // Replace any chosen double type by its better representative for cost one.
                    // Delete any other double type for cost two, then collapse the triangles.
                    for(int keepR=0;keepR<=doubleRows;++keepR)
                        for(int keepC=0;keepC<=doubleCols;++keepC){
                            int bound=2*(doubleRows+doubleCols)-keepR-keepC+3*isolated+
                                single[i+u-isolated+keepR][j+v-isolated+keepC];
                            best=min(best,bound);
                        }
                    collapsedBound=max(collapsedBound,best);
                }
                if(collapsedBound<=budget)continue;
                return false;
            }
        }
        return true;
    }
};

using Key=tuple<vector<int>,vector<int>,int>;
struct Audit{
    int d, ceiling; bool record; long long visited=0;
    map<pair<int,Matrix>,long long> cases;
    map<Key,bool> cache;
    map<pair<Matrix,int>,bool> refined;
    bool visit(const Matrix& h,int t,int first,Word cr,Word cc,Word lr,Word lc,
               Word blockedCols,Word usedCol,int cross){
        ++visited;
        int budget=ceiling-t*d+cross;
        Word liveCols=0;int a=0,edges=0;Matrix live;
        for(Word row:h)if(!(row&lc) && (row&~blockedCols)){
            Word visible=row&~blockedCols;live.push_back(visible);liveCols|=visible;
            ++a;edges+=popcount(visible);
        }
        int b=popcount(liveCols);
        if(min(3*min(a+b,edges), 2*edges+min(a,b))>budget){
            if(record){
                Matrix compressed=transpose(transpose(live));
                sort(compressed.begin(),compressed.end());
                ++cases[{budget,compressed}];
            }
            vector<int> rows,cols;
            for(Word row:live)rows.push_back(popcount(row));
            for(Word x=liveCols;x;x&=x-1){
                int degree=0;for(Word row:live)degree+=bool(row&(x&-x));cols.push_back(degree);
            }
            sort(rows.begin(),rows.end());sort(cols.begin(),cols.end());
            bool flip=cols<rows; if(flip)swap(rows,cols);
            Key key{rows,cols,budget};
            auto it=cache.find(key);
            if(it==cache.end())it=cache.emplace(key,Residual(rows,cols).fits(budget)).first;
            if(!it->second){
                Matrix pattern=flip?transpose(live):live;
                sort(pattern.begin(),pattern.end());
                auto key2=make_pair(pattern,budget);
                if(!refined.contains(key2)){
                    Residual bounds(rows,cols);
                    bounds.refine(pattern);
                    refined.emplace(key2,bounds.fits(budget));
                }
                if(!refined.at(key2)){
                cout<<"  unresolved relaxation: types "<<h.size()<<" centers "<<t<<" crossings "<<cross
                    <<" live "<<a<<'x'<<b<<" edges "<<edges<<" residual budget "<<budget
                    <<" center masks "<<cr<<','<<cc<<" leaf masks "<<lr<<','<<lc<<'\n';
                return false;
                }
            }
        }
        if(!edges||t==10)return true;
        Word neighborsCR=0;
        for(Word x=cr;x;x&=x-1)neighborsCR|=h[countr_zero(x)];
        for(int i=first;i<int(h.size());++i){
            Word row=h[i];if(row&lc)continue;
            for(Word x=row&~(blockedCols|usedCol);x;x&=x-1){
                Word col=x&-x;
                if(!(col&neighborsCR) && !visit(h,t+1,i+1,cr|bit(i),cc,lr,lc|col,
                    blockedCols,usedCol|col,cross+popcount(row&cc)))return false;
                if(!(row&cc) && !visit(h,t+1,i+1,cr,cc|col,lr|bit(i),lc,
                    blockedCols|row,usedCol|col,cross+popcount(h[countr_zero(col)]&cr)))return false;
            }
        }
        return true;
    }
};
#ifndef SMALL_ORDER_LIBRARY
int main(int argc,char** argv){
    if(argc<2)return 2;
    int q=stoi(argv[1]);
    if(q<4 || q>16)return 2;  // The full-star reduction needs q*q+q+1 >= 4*(q+1).
    int arg=2,ceiling=10*q-2;
    if(arg<argc && string(argv[arg])=="--upper"){
        if(++arg==argc)return 2;
        ceiling=stoi(argv[arg++]);
        if(ceiling<0 || ceiling>1000)return 2;
    }
    if(argc-arg>1)return 2;
    init();
    Audit audit{};
    audit.d=q+1;audit.ceiling=ceiling;audit.record=arg<argc;
    set<Matrix> checked;int count=0;
    for(int a=0;a<2;++a)for(int b=0;b<2;++b)for(int c=0;c<4;++c)for(int e=0;e<4;++e)for(int out=1;out<8;++out){
        ++count;
        auto h=build({0,0,a,b,c,e},out);
        if(checked.insert(h).second && !audit.visit(h,0,0,0,0,0,0,0,0,0)){
            cout<<"INCONCLUSIVE q "<<q<<" wiring arms "<<a<<','<<b<<','<<c<<','<<e<<" output "<<out<<'\n';
            return 1;
        }
    }
    if(audit.record){
        ofstream output(argv[arg]);
        for(const auto& [key,n]:audit.cases){
            output<<key.first<<' '<<n;
            for(Word row:key.second)output<<' '<<row;
            output<<'\n';
        }
        if(!output)return 2;
    }
    cout<<"PASS q "<<q<<" upper "<<ceiling<<" wirings "<<count<<" hosts "<<checked.size()
        <<" frames "<<audit.visited<<" residual tests "<<audit.cache.size()<<" refined "<<audit.refined.size()<<'\n';
    return count==448 && checked.size()==15 && audit.visited==39917148 ? 0:2;
}
#endif
