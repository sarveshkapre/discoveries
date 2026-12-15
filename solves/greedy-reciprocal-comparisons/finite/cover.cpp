#include "bits.cpp"

// Certify [0,T) by grouping congruent x=y+jW together, 0<=y<W.
// For a fixed k, the same representation of y-kW on the earlier
// weights works simultaneously for all needed j by giving W the
// coefficient k+j. Reduce each signed budget by the worst-case cost.
// The residual test handles values where this sufficient condition fails.
bool covers(const Solver& sol, int d, I W, I T, int p,int q,bool multiples){
    // With multiples=true only x>W can matter.
    if(T<=0)return true;
    if(!W)return T<=1;
    Solver::Block common,row;
    constexpr int blk=Solver::blk;
    for(I y=0;y<min(W,T);y+=64*blk){
        common.fill(0);
        int J=(T-y-1)/W;
        assert(J<=p);
        int count=(min(W,T)-y>=64*blk?blk:(min(W,T)-y+63)/64);
        int k=2*y>=W;
        auto united=[&](int shift){
            int a=p-max(shift+J,0),b=q-max(-shift,0);
            return a>=0 && b>=0 && sol.occupy(y-shift*W,a,b,d-1,common,0,count);
        };
        if(united(k)||united(1-k))continue;
        for(int j=J;j>=(multiples?1:0);j--){
            I x=y+j*W;
            row=common;
            if(sol.occupy(x,p,q,d,row,0,count))continue;
            for(int i=0;i<count;i++){
                U missing=~row[i];
                while(missing){
                    I a=x+64*i+std::countr_zero(missing);
                    if(a>=T || a>=W*(j+1))break;
                    if(!multiples)return false;
                    if(a<=W){missing&=missing-1;continue;}
                    int s=2;
                    while(s<=p && s*a<=p*W && !(sol.hit(s*a,p,p-s,d,1)&1))s++;
                    if(s>p || s*a>p*W)return false;
                    missing&=missing-1;
                }
            }
        }
    }
    return true;
}
int main(){
    int h,n;
    I G;
    if(!(cin>>h>>n>>G))return 1;
    {
        assert(h>=3 && h<=200 && n>=2 && n<=60);
        Solver sol(h,60);
        I previous=0;
        for(int d=1;d<=n;d++){
            I expected;
            if(!(cin>>expected)||expected<=previous||expected>100000000000000LL)return 1;
            if(expected>h*previous+1)return 1;
            if(!covers(sol,d-1,previous,expected,h,h-1,true)){
                cerr<<"h="<<h<<", d="<<d<<" failed before "<<expected<<endl;
                return 1;
            }
            sol.add(expected);
            previous=expected;
        }
        if(G<1 || G>(h-1)*previous+1 || !covers(sol,n,previous,G,h-1,h-1,false))return 1;
        cout<<h<<" "<<n<<" "<<G<<endl;
    }
    cin>>ws;
    if(!cin.eof())return 1;
}
