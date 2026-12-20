// Produces proposed trees. The Python checkers reconstruct the domains
// and verify every leaf without relying on the completeness of this search.
#include <array>
#include <fstream>
#include <string>
using Int = long long;
inline Int floor_div(Int v,Int d) {return v/d-(v%d<0);}
inline Int ceil_div(Int v,Int d) {return v/d+(v%d>0);}

#include <algorithm>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Wide = __int128_t;
Int cutoff = 1;
constexpr int dim = 6;

constexpr int subsets = 1 << dim;

struct Affine {
  Int slope = 0;
  Int offset = 0;

  Int at(Int n) const { return slope*n+offset; }
  Affine operator+(Affine b) const { return {slope+b.slope,offset+b.offset}; }
  Affine operator-(Affine b) const { return {slope-b.slope,offset-b.offset}; }
  Affine operator*(Int k) const { return {slope*k,offset*k}; }
  bool operator==(const Affine &) const = default;
};

constexpr Affine zero{}, one{0,1};

bool le(Affine a, Affine b) {
  return a.slope <= b.slope && a.at(cutoff) <= b.at(cutoff);
}

// When two bounds coincide at the left endpoint but diverge thereafter,
// iteration can amplify their slopes. Discard a very large proposed
// bound. Omitting a deduction is harmless. All leaves are checked separately.
bool large(Affine x) {
  return std::abs(x.slope)>10000000 || std::abs(x.offset)>10000000;
}

bool lower(Affine &target, Affine next) {
  if (large(next) || next == target || !le(next,target)) return false;
  target = next;
  return true;
}

bool raise(Affine &target, Affine next) {
  if (large(next) || next == target || !le(target,next)) return false;
  target = next;
  return true;
}

using Digits = std::array<Affine,dim+1>;
using Radices = std::array<Digits,dim+1>;
using WideWeights = std::array<Wide,dim+1>;

struct Box {
  std::array<Affine,dim> low, high;
};

struct Region {
  std::array<Affine,subsets> low, high;
};

struct Cut {
  int mask;
  bool lower;
  Affine bound;

  Cut complement() const {
    return {mask,!lower,bound+one*(lower ? -1 : 1)};
  }
};

struct Witness {
  Int copies;
  std::array<Int,dim> carries;
  std::vector<Cut> requirements;
};

Region region(Box box) {
  Region r{};
  for (int mask=1; mask<subsets; ++mask) {
    const int bit=std::countr_zero(static_cast<unsigned>(mask));
    r.low[mask]=r.low[mask^(1<<bit)]+box.low[bit];
    r.high[mask]=r.high[mask^(1<<bit)]+box.high[bit];
  }
  return r;
}

bool empty(const Region &r) {
  for (int mask=1; mask<subsets; ++mask) {
    if (le(r.high[mask]+one,r.low[mask])) return true;
  }
  return false;
}

bool holds(const Region &r, Cut c) {
  return c.lower ? le(c.bound,r.low[c.mask]) : le(r.high[c.mask],c.bound);
}

// A hint identifies one of six valid deductions for two disjoint masks.
// Its two printable bytes encode a rule number, 0 through 1805.
void apply(Region &r, Cut c, std::string &hints) {
  if (c.lower) r.low[c.mask]=c.bound;
  else r.high[c.mask]=c.bound;
  for (int pass=0; pass<dim && !empty(r); ++pass) {
    bool changed=false;
    int rule=0;
    auto record = [&](bool used){
      if(used){
        changed=true;
        hints += char(33+rule%64);
        hints += char(33+rule/64);
      }
      ++rule;
    };
    for (int a=1; a<subsets; ++a) {
      for (int b=a+1; b<subsets; ++b) {
        if (a&b) continue;
        const int m=a|b;
        record(raise(r.low[m],r.low[a]+r.low[b]));
        record(lower(r.high[m],r.high[a]+r.high[b]));
        record(raise(r.low[a],r.low[m]-r.high[b]));
        record(lower(r.high[a],r.high[m]-r.low[b]));
        record(raise(r.low[b],r.low[m]-r.high[a]));
        record(lower(r.high[b],r.high[m]-r.low[a]));
        if (changed && (le(r.high[m]+one,r.low[m]) || le(r.high[a]+one,r.low[a]) || le(r.high[b]+one,r.low[b]))) return;
      }
    }
    if (!changed) break;
  }
}

Digits below_weight(const Radices &rows, int index) {
  Digits cap=rows[index];
  int k=0;
  while(k<index && cap[k]==zero)++k;
  if(k>=index || !le(one,cap[k]))std::abort();
  cap[k]=cap[k]-one;
  if(k) {
    auto rest=below_weight(rows,k);
    std::copy_n(rest.begin(),k,cap.begin());
  }
  return cap;
}

Digits predecessor(const Radices &rows, Digits cap) {
  for (int i=0; i<dim; ++i) {
    if (cap[i] == zero) continue;
    if (!le(one,cap[i])) std::abort();
    cap[i]=cap[i]-one;
    if (i>0) {
      const auto lower=below_weight(rows,i);
      std::copy_n(lower.begin(),i,cap.begin());
    }
    return cap;
  }
  std::abort();
}

void canonical_boxes(const Radices &rows, int index, Digits cap, Box b,
                     std::vector<Box> &out) {
  if (index==0) {
    b.high[0]=cap[0];
    out.push_back(b);
    return;
  }
  if (le(one,cap[index])) {
    b.high[index]=cap[index]-one;
    canonical_boxes(rows,index-1,below_weight(rows,index),b,out);
  } else if (cap[index]!=zero) {
    std::abort();
  }
  b.low[index]=b.high[index]=cap[index];
  canonical_boxes(rows,index-1,cap,b,out);
}

struct CarryBuilder {
  const Radices &rows;
  const WideWeights &weights;
  const Box &box;
  const Region &domain;
  Affine h;
  Int copies;
  std::vector<Witness> &witnesses;
  WideWeights low_tail{}, high_tail{};

  void record(const Digits &offsets, std::array<Int,dim> carries) {
    if (!le(zero,offsets[dim]) || carries[0]<-1) return;
    const Affine pos=h-offsets[dim], neg=h-one*copies;
    if (!le(zero,pos) || !le(zero,neg)) return;
    Witness w{copies,carries,{}};
    std::array<Affine,subsets> sums{};
    for (int mask=1; mask<subsets; ++mask) {
      const int bit=std::countr_zero(static_cast<unsigned>(mask));
      sums[mask]=sums[mask^(1<<bit)]+offsets[bit];
      const Affine hi=pos-sums[mask], lo=neg*(-1)-sums[mask];
      if (hi.slope%copies || lo.slope%copies) std::abort();
      const Cut high{mask,false,{hi.slope/copies,floor_div(hi.offset,copies)}};
      const Cut low{mask,true,{lo.slope/copies,ceil_div(lo.offset,copies)}};
      if (holds(domain,high.complement()) || holds(domain,low.complement())) return;
      if (!holds(domain,high)) w.requirements.push_back(high);
      if (!holds(domain,low)) w.requirements.push_back(low);
    }
    witnesses.push_back(std::move(w));
  }

  void enumerate(int index, const Digits &offsets, std::array<Int,dim> carries,
                 Int positive, Int negative) {
    const Int H=h.at(cutoff);
    if (positive>H || negative>H-copies) return;
    if (index==0) {
      record(offsets,carries);
      return;
    }
    Wide tail=0;
    for (int j=0;j<index;++j) tail+=offsets[j].at(cutoff)*weights[j];
    const Wide w=weights[index], next=weights[index-1];
    const Wide lo=copies*low_tail[index]+tail-H*next;
    const Wide hi=copies*high_tail[index]+tail+(H-copies)*next;
    const Int first=static_cast<Int>(lo/w+(lo%w>0));
    const Int last=static_cast<Int>(hi/w-(hi%w<0));
    for (Int k=first;k<=last;++k) {
      auto shifted=offsets;
      shifted[index]=shifted[index]+one*k;
      carries[dim-index]=k;
      for (int j=0;j<index;++j) shifted[j]=shifted[j]-rows[index][j]*k;
      const Int low=shifted[index].at(cutoff)+(index==dim ? 0 : copies*box.low[index].at(cutoff));
      const Int high=shifted[index].at(cutoff)+(index==dim ? 0 : copies*box.high[index].at(cutoff));
      enumerate(index-1,shifted,carries,positive+std::max(0LL,low),negative-std::min(0LL,high));
    }
  }

  void run(Affine top) {
    Digits offsets{};
    offsets[dim]=top*copies;
    for (int i=0;i<dim;++i) {
      low_tail[i+1]=low_tail[i]+box.low[i].at(cutoff)*weights[i];
      high_tail[i+1]=high_tail[i]+box.high[i].at(cutoff)*weights[i];
    }
    enumerate(dim,offsets,{},0,0);
  }
};

struct Node {
  enum { impossible, covered, branch, parity } kind;
  size_t witness;
  Cut cut;
  std::string first{},second{};
};

struct Cover {
  const std::vector<Witness> &witnesses;
  std::vector<Node> nodes;

  bool run(const Region &r, const std::vector<size_t> &allowed, int depth=0) {
    if (empty(r)) {
      nodes.push_back({Node::impossible,0,{}});
      return true;
    }
    if (depth>200 || nodes.size()>200000) return false;
    std::vector<size_t> live;
    size_t closest=2*subsets;
    Cut split{};
    for (size_t i : allowed) {
      bool possible=true;
      size_t unknown=0;
      Int weakness=0;
      Cut next{};
      for (Cut c : witnesses[i].requirements) {
        if (holds(r,c)) continue;
        if (holds(r,c.complement())) {
          possible=false;
          break;
        }
        const Int v=c.lower ? c.bound.at(cutoff+100)-r.low[c.mask].at(cutoff+100)
                            : r.high[c.mask].at(cutoff+100)-c.bound.at(cutoff+100);
        if (++unknown==1 || v>weakness) {
          weakness=v;
          next=c;
        }
      }
      if (!possible) continue;
      if (unknown==0) {
        nodes.push_back({Node::covered,i,{}});
        return true;
      }
      live.push_back(i);
      if (unknown<closest) {
        closest=unknown;
        split=next;
      }
    }
    if (live.empty()) {
      // A+B+(A xor B)=2*(A union B) on subset sums.
      for(int a=1;a<subsets;++a) if(r.low[a]==r.high[a])
        for(int b=a+1;b<subsets;++b) {
          const int c=a^b;
          if(r.low[b]!=r.high[b] || r.low[c]!=r.high[c])continue;
          const auto t=r.low[a]+r.low[b]+r.low[c];
          if(t.slope%2==0 && t.offset%2!=0){
            nodes.push_back({Node::parity,0,{a,false,{0,b}}});
            return true;
          }
        }
      return false;
    }
    nodes.push_back({Node::branch,0,split});
    Region yes=r, no=r;
    apply(yes,split,nodes.back().first);
    apply(no,split.complement(),nodes.back().second);
    return run(yes,live,depth+1) && run(no,live,depth+1);
  }
};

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

int finite() {
  Int h=0;
  while (std::cin>>h) {
    WideWeights w{};
    Radices rows{};
    Wide x=0;
    auto next=[&]() {
      std::string s;
      if(!(std::cin>>s))return false;
      x=0;
      for(char c:s) {
        if(c<'0'||c>'9'||x>=((Wide)1<<120))return false;
        x=x*10+c-'0';
      }
      return true;
    };
    for (int i=0;i<=dim;++i) {
      if (!next() || x<1) return 1;
      w[i]=x;
      for (int j=i-1;j>=0;--j) {
        rows[i][j]={0,static_cast<Int>(x/w[j])};
        x%=w[j];
      }
    }
    if (!next() || h<1 || h>99999 || x<=w[dim]) return 2;
    const auto p=static_cast<Int>(x/w[dim]);
    for (Int q=std::max(1LL,p-1);q<=p;++q) {
      std::vector<Box> boxes;
      intervals(w,dim-1,q==p?x%w[dim]:w[dim],{},boxes);
      for (const auto &b:boxes) {
        auto r=region(b);
        std::vector<Witness> candidates;
        for (Int s=1;s<=std::min(h/q,6LL);++s)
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
          if (node.kind==Node::parity)std::cout<<"P "<<node.cut.mask<<' '<<node.cut.bound.offset<<'\n';
          else if (node.kind==Node::impossible) std::cout<<"X\n";
          else if (node.kind==Node::branch)
            std::cout<<"C "<<node.cut.mask<<' '<<node.cut.lower<<' '<<node.cut.bound.offset<<'\n'<<'~'<<node.first<<'\n'<<'~'<<node.second<<'\n';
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
  return std::cin.eof() ? 0 : 1;
}

// Each input line lists the residue followed by all of the affine
// digits up to the chosen position. The last row is the target.
int infinite() {
  std::ostream& certificates=std::cout;
  int r=0;
  while (std::cin >> r) {
    if (r<0 || r>=600) return 4;
    const Affine H{600,r};
    WideWeights weights{};
    weights[0]=1;
    Radices rows{};
    Digits target{};
    for (int i=1; i<=dim+1; ++i) {
      auto& row=i==dim+1 ? target : rows[i];
      for(int j=0;j<i;++j) {
        if (!(std::cin >> row[j].slope >> row[j].offset)) return 4;
        if(i<=dim) weights[i]+=row[j].at(cutoff)*weights[j];
      }
    }
    for (bool full : {true,false}) {
      const Affine top=target[dim]-one*(full ? 1 : 0);
      std::vector<Box> boxes;
      const Digits cap=full ? below_weight(rows,dim) : predecessor(rows,target);
      canonical_boxes(rows,dim-1,cap,{},boxes);
      for (size_t i=0;i<boxes.size();++i) {
        const Box &box=boxes[i];
        const Region d=region(box);
        std::vector<Witness> candidates;
        for (Int s : {1,2}) CarryBuilder{rows,weights,box,d,H,s,candidates}.run(top);
        std::vector<size_t> allowed(candidates.size());
        std::iota(allowed.begin(),allowed.end(),0);
        Cover cover{candidates,{}};
        if (!cover.run(d,allowed)) {
          std::cerr<<"Coverage failed at residue "<<r<<", full="<<full<<", box="<<i
                   <<", nodes="<<cover.nodes.size()<<'\n';
          return 5;
        }
        certificates<<"B "<<r<<' '<<full<<' '<<i<<' '<<top.slope<<' '<<top.offset;
        for (Affine a : box.low) certificates<<' '<<a.slope<<' '<<a.offset;
        for (Affine a : box.high) certificates<<' '<<a.slope<<' '<<a.offset;
        certificates<<'\n';
        for (const Node &node : cover.nodes) {
          if (node.kind==Node::parity){
            certificates<<"P "<<node.cut.mask<<' '<<node.cut.bound.offset<<'\n';
          } else if (node.kind==Node::impossible) {
            certificates<<"X\n";
          } else if (node.kind==Node::branch) {
            certificates<<"C "<<node.cut.mask<<' '<<node.cut.lower<<' '
                        <<node.cut.bound.slope<<' '<<node.cut.bound.offset<<'\n'<<'~'<<node.first<<'\n'<<'~'<<node.second<<'\n';
          } else {
            const auto &w=candidates[node.witness];
            certificates<<"W "<<w.copies;
            for (Int k : w.carries) certificates<<' '<<k;
            certificates<<'\n';
          }
        }
      }
    }
  }
  return std::cin.eof() ? 0 : 1;
}

int main(int argc,char** argv) {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  if(argc!=2) return 1;
  std::string mode=argv[1];
  if(std::getenv("START"))cutoff=std::atoi(std::getenv("START"));
  if(cutoff<1||cutoff>24)return 6;
  if(mode=="finite") return finite();
  if(mode=="tail") return infinite();
  return 1;
}
