// Independent p=5 transfer check at r=1,2,3. No floating point operations.
// Each of the three phases is applied by multiplying a single Pascal matrix
// by a different combination of the incoming rows. Right boundary 0 of the
// third product gives the terminating map, not a continuation.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using std::vector;
using Z=std::uint32_t;
using Wide=std::uint64_t;
using Row=vector<Z>;
constexpr int power5(int n) {return n ? 5*power5(n-1):1;}

template<int R> struct Certificate {
    static_assert(R>=1 && R<=3);
    static constexpr int letters=3*R, scale=power5(R), stride=letters*scale+1;
    static constexpr Z mod=power5(letters);
    static constexpr int width=6*stride;
    // Even the sum with weights 2,1,1 would fit all unreduced partial products.
    static_assert(Wide(4)*stride*mod*mod < (Wide(1)<<63));
    using Matrix=vector<Row>;
    vector<Matrix> matrices;
    vector<Row> rows;
    vector<int> pivots;
    Certificate():matrices(stride),pivots(width*letters,-1) {
        Matrix bin(stride);
        for(int n=0;n<stride;++n) {
            bin[n].assign(n+1,1);
            for(int j=1;j<n;++j)bin[n][j]=(bin[n-1][j-1]+bin[n-1][j])%mod;
        }
        for(int factor:{scale,scale/5})for(int x=1;x<=letters;++x) {
            int n=x*factor;
            Matrix& m=matrices[n];
            if(!m.empty())continue;
            m.resize(n);
            for(int i=0;i<n;++i) {
                m[i].resize(n-i);
                for(int j=0;j<n-i;++j)m[i][j]=Wide(bin[n-1][i])*bin[n-1-i][j]%mod;
            }
        }
    }
    Z step(const Row& in,Row& out,int off,int n) const {
        vector<std::array<Wide,3>> dst(n,{0,0,0});
        const auto& m=matrices[n];
        for(int i=0;i<n;++i) {
            Wide a=in[off+i], b=in[off+stride+i], c=in[off+2*stride+i+1];
            if(!(a|b|c))continue;
            for(int j=0;j<n-i;++j) {
                Wide z=m[i][j];
                dst[j][0]+=a*z;
                dst[j][1]+=(2*a+b)*z;
                dst[j][2]+=(a+b+c)*z;
            }
        }
        for(int j=0;j<n;++j) {
            out[off+j+1]=dst[j][0]%mod;
            out[off+stride+j]=dst[j][1]%mod;
            if(j)out[off+2*stride+j]=dst[j][2]%mod;
        }
        return dst[0][2]%mod;
    }
    void reduce(Row z) {
        constexpr Wide offset=Wide(mod)*mod;
        for(int j=0;j<width;++j)if(z[j]) {
            int t=0;
            Wide u=z[j];
            while(u%5==0) {u/=5;++t;}
            int &p=pivots[j*letters+t];
            if(p<0) {
                // The inverse of the unit part, by Euler's theorem.
                Wide inv=1;
                for(int n=4*(mod/5)-1;n;n>>=1) {
                    if(n&1)inv=inv*u%mod;
                    u=u*u%mod;
                }
                for(int a=j;a<width;++a)z[a]=inv*z[a]%mod;
                if(int(z[j])!=power5(t))throw std::logic_error("unit inverse");
                p=int(rows.size());
                rows.push_back(std::move(z));
                return;
            }
            const Row& base=rows[p];
            for(int a=j;a<width;++a)z[a]=(z[a]+offset-u*base[a])%mod;
            if(z[j])throw std::logic_error("pivot");
        }
    }
    void run() {
        Row initial(width);
        initial[0]=initial[3*stride]=1;
        reduce(initial);
        unsigned transitions=0;
        for(unsigned i=0;i<rows.size();++i)for(int x=1;x<=letters;++x) {
            Row z(width);
            Z hi=step(rows[i],z,0,scale*x);
            Z lo=step(rows[i],z,3*stride,(scale/5)*x);
            if(hi!=lo)throw std::logic_error("nonzero output");
            ++transitions;
            reduce(std::move(z));
        }
        std::cout<<"p=5, r="<<R<<": "<<rows.size()<<" spanning vectors, "<<transitions
                 <<" exact transitions"<<std::endl;
    }
};
int main() {
    Certificate<1>().run();
    Certificate<2>().run();
    Certificate<3>().run();
}
