// Untrusted certificate producer. Inputs are h, the six weights and the
// proposed seventh. The Python checker independently builds all domains.
#define GREEDY_COVER_LIBRARY
#include "affine_cover.cpp"

void intervals(const WideWeights &w, int i, Wide limit, Box b, std::vector<Box> &out) {
  if (!limit) return;
  const Int t=static_cast<Int>((limit-1)/w[i]);
  if (i && t) {
    b.high[i]={0,t-1};
    intervals(w,i-1,w[i],b,out);
  }
  b.high[i]={0,t};
  if (!i) out.push_back(b);
  else {
    b.low[i]=b.high[i];
    intervals(w,i-1,limit-t*w[i],b,out);
  }
}

int main() {
  Int h=0;
  while (std::cin>>h) {
    WideWeights w{};
    Radices rows{};
    Int x=0;
    for (int i=0;i<=dim;++i) {
      if (!(std::cin>>x) || x<1) return 1;
      w[i]=x;
      for (int j=i-1;j>=0;--j) {
        rows[i][j]={0,static_cast<Int>(x/w[j])};
        x%=w[j];
      }
    }
    if (!(std::cin>>x) || h<1 || h>1199 || x<=w[dim]) return 2;
    const auto p=static_cast<Int>(x/w[dim]);
    for (Int q=std::max(1LL,p-1);q<=p;++q) {
      std::vector<Box> boxes;
      intervals(w,dim-1,q==p?x%w[dim]:w[dim],{},boxes);
      for (const auto &b:boxes) {
        auto r=region(b);
        std::vector<Witness> candidates;
        for (Int s=1;s<=h/q;++s)
          CarryBuilder{rows,w,b,r,{0,h},s,candidates}.run({0,q});
        std::erase_if(candidates,[](const Witness &v){return v.carries[0]<-1;});
        std::vector<size_t> allowed(candidates.size());
        std::iota(allowed.begin(),allowed.end(),0);
        Cover cover{candidates,{}};
        if (!cover.run(r,allowed)) {
          std::cerr<<"No certificate h="<<h<<" q="<<q<<'\n';
          return 3;
        }
        for (const auto &node:cover.nodes) {
          if (node.kind==Node::impossible) std::cout<<"X\n";
          else if (node.kind==Node::branch)
            std::cout<<"C "<<node.cut.mask<<' '<<node.cut.lower<<' '<<node.cut.bound.offset<<'\n';
          else {
            const auto &v=candidates[node.witness];
            std::cout<<"W "<<v.copies;
            for (Int k:v.carries) std::cout<<' '<<k;
            std::cout<<'\n';
          }
        }
      }
    }
    std::cout<<"E "<<h<<'\n';
  }
}
