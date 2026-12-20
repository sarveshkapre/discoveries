// Given an incidence prediction on singleton types, bound its signed score on all
// selections of i rows and j columns. Split rows into blocks to keep enumeration finite.
using Grid = array<array<int,27>,27>;
struct Profile { Grid low{}, upper{}; };

Profile profile(const Matrix& h,int b,int blockSize){
    int a=h.size();
    Profile all;
    for(int start=0;start<a;start+=blockSize){
        int k=min(blockSize,a-start);
        // Price only row pairs that occur together in many host columns. Each can
        // be simultaneously true on at most one line, regardless of the chosen columns.
        struct Price { int scale; vector<int> pairs, reward; };
        vector<Price> prices;
        vector<int> columnMask(b);
        for(int c=0;c<b;++c)for(int r=0;r<k;++r)
            if(h[start+r]&bit(c))columnMask[c]|=1<<r;
        for(int frequency:{2,3,4})for(int scale:{1,2,3}){
            Price price{scale, vector<int>(1<<k), vector<int>(1<<k)};
            vector<int> neighbors(k);
            for(int r=0;r<k;++r)for(int s=0;s<r;++s)
                if(popcount(h[start+r]&h[start+s])>=frequency){
                    neighbors[r]|=1<<s;neighbors[s]|=1<<r;
                }
            for(int mask=1;mask<(1<<k);++mask){
                int r=countr_zero(unsigned(mask));
                price.pairs[mask]=price.pairs[mask&(mask-1)]+popcount(unsigned(mask&neighbors[r]));
                price.reward[mask]=2*scale*popcount(unsigned(mask))-2*price.pairs[mask];
            }
            for(int r=0;r<k;++r)for(int mask=0;mask<(1<<k);++mask)
                if(mask&(1<<r))price.reward[mask]=max(price.reward[mask],price.reward[mask^(1<<r)]);
            prices.push_back(std::move(price));
        }
        Profile part;
        for(auto& r:part.low)r.fill(10000);
        for(auto& r:part.upper)r.fill(-10000);
        for(int mask=0;mask<(1<<k);++mask){
            int i=popcount(unsigned(mask));
            array<int,27> degrees{};
            for(int t=0;t<k;++t)if((mask>>t)&1)
                for(Word x=h[start+t];x;x&=x-1)++degrees[countr_zero(x)];
            sort(degrees.begin(),degrees.begin()+b);
            int lo=0,hi=0;array<int,27> best{};
            for(int j=0;j<=b;++j){
                if(j){lo+=degrees[j-1];hi+=degrees[b-j];}
                part.low[i][j]=min(part.low[i][j],lo);
                best[j]=min(hi,2*z[i][j]-lo);
            }
            // t * signed score <= 2*binom(i,2) + sum of the j largest column bounds.
            for(int t=1;t<=min(i,5);++t){
                array<int,27> gains{};
                for(int c=0;c<b;++c){
                    int l=degrees[c], e=min(t+1,l);
                    gains[c]=t*(2*e-l)-e*(e-1);
                }
                sort(gains.begin(),gains.begin()+b,greater<int>());
                int sum=i*(i-1);
                for(int j=1;j<=b;++j){sum+=gains[j-1];best[j]=min(best[j],sum/t);}
            }
            for(auto& p:prices){
                array<int,27> val{};
                for(int c=0;c<b;++c){
                    int y=mask&columnMask[c];
                    val[c]=p.reward[y]-p.scale*popcount(unsigned(y));
                }
                sort(val.begin(),val.begin()+b,greater<int>());
                int sum=2*p.pairs[mask];
                for(int j=1;j<=b;++j){sum+=val[j-1];best[j]=min(best[j],sum/p.scale);}
            }
            for(int j=0;j<=b;++j)part.upper[i][j]=max(part.upper[i][j],best[j]);
        }
        Profile next;
        for(auto& r:next.low)r.fill(10000);
        for(auto& r:next.upper)r.fill(-10000);
        for(int i=0;i<=start;++i)for(int l=0;l<=k;++l)for(int j=0;j<=b;++j){
            next.low[i+l][j]=min(next.low[i+l][j],all.low[i][j]+part.low[l][j]);
            next.upper[i+l][j]=max(next.upper[i+l][j],all.upper[i][j]+part.upper[l][j]);
        }
        all=next;
    }
    return all;
}

Matrix transpose(const Matrix& h){
    Word columns=0;for(Word x:h)columns|=x;
    Matrix out;
    for(Word x=columns;x;x&=x-1){
        Word row=0; for(unsigned i=0;i<h.size();++i)if(h[i]&(x&-x))row|=bit(i);
        out.push_back(row);
    }
    return out;
}
