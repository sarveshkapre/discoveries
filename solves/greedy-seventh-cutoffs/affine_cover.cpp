#include "prefix.hpp"

#include <algorithm>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Wide = __int128_t;
constexpr Int cutoff = 200;
constexpr int dim = 5;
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

bool lower(Affine &target, Affine next) {
  if (next == target || !le(next,target)) return false;
  target = next;
  return true;
}

bool raise(Affine &target, Affine next) {
  if (next == target || !le(target,next)) return false;
  target = next;
  return true;
}

using Digits = std::array<Affine,6>;
using Radices = std::array<Digits,6>;
using WideWeights = std::array<Wide,6>;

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

void apply(Region &r, Cut c) {
  if (c.lower) r.low[c.mask]=c.bound;
  else r.high[c.mask]=c.bound;
  for (int pass=0; pass<dim && !empty(r); ++pass) {
    bool changed=false;
    for (int a=1; a<subsets; ++a) {
      for (int b=a+1; b<subsets; ++b) {
        if (a&b) continue;
        const int m=a|b;
        changed |= raise(r.low[m],r.low[a]+r.low[b]);
        changed |= lower(r.high[m],r.high[a]+r.high[b]);
        changed |= raise(r.low[a],r.low[m]-r.high[b]);
        changed |= lower(r.high[a],r.high[m]-r.low[b]);
        changed |= raise(r.low[b],r.low[m]-r.high[a]);
        changed |= lower(r.high[b],r.high[m]-r.low[a]);
      }
    }
    if (!changed) break;
  }
}

Radices radix_rows(int residue, const AffineDigits &sixth) {
  const int r=residue%30, j=residue/30, k=r/6, parity=residue%2;
  constexpr int quartic[6][4]={{0,0,0,1},{0,1,0,2},{1,1,0,1},
                              {2,0,1,3},{3,0,1,2},{3,1,1,5}};
  const auto *t=quartic[r%6];
  const Int m=(residue+1)/2;
  Radices rows{};
  rows[1][0]={300,residue+1};
  rows[2][0]=one;
  rows[2][1]={300,residue};
  rows[3][0]={150,m+1-parity};
  rows[3][1]={150,m-parity};
  rows[3][2]={150,m};
  rows[4][0]=parity ? Affine{250,25*j+5*k+t[3]} : Affine{50,5*j+k+t[3]};
  rows[4][1]={50,5*j+k+t[2]};
  rows[4][2]={50,5*j+k+t[1]};
  rows[4][3]={200,20*j+4*k+t[0]};
  for (int i=0; i<5; ++i) {
    const Int s=sixth[r][4-i], b=sixth[r][9-i];
    rows[5][i]={10*s,j*s+b};
  }
  return rows;
}

Digits below_weight(const Radices &rows, int index) {
  Digits cap=rows[index];
  if (!le(one,cap[0])) std::abort();
  cap[0]=cap[0]-one;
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
    if (!le(zero,offsets[5])) return;
    const Affine pos=h-offsets[5], neg=h-one*copies;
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
      carries[5-index]=k;
      for (int j=0;j<index;++j) shifted[j]=shifted[j]-rows[index][j]*k;
      const Int low=shifted[index].at(cutoff)+(index==5 ? 0 : copies*box.low[index].at(cutoff));
      const Int high=shifted[index].at(cutoff)+(index==5 ? 0 : copies*box.high[index].at(cutoff));
      enumerate(index-1,shifted,carries,positive+std::max(0LL,low),negative-std::min(0LL,high));
    }
  }

  void run(Affine top) {
    Digits offsets{};
    offsets[5]=top*copies;
    for (int i=0;i<dim;++i) {
      low_tail[i+1]=low_tail[i]+box.low[i].at(cutoff)*weights[i];
      high_tail[i+1]=high_tail[i]+box.high[i].at(cutoff)*weights[i];
    }
    enumerate(5,offsets,{},0,0);
  }
};

struct Node {
  enum { impossible, covered, branch } kind;
  size_t witness;
  Cut cut;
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
    if (live.empty()) return false;
    nodes.push_back({Node::branch,0,split});
    Region yes=r, no=r;
    apply(yes,split);
    apply(no,split.complement());
    return run(yes,live,depth+1) && run(no,live,depth+1);
  }
};

#ifndef GREEDY_COVER_LIBRARY
int main(int argc, char **argv) {
  if (argc!=6) return 1;
  AffineDigits sixth{};
  if (!read_digits(argv[1],sixth)) return 2;
  std::ifstream fitted(argv[2]);
  std::string header;
  std::getline(fitted,header);
  std::ofstream certificates(argv[5]);
  if (!fitted || !certificates) return 3;
  const int first=std::atoi(argv[3]), last=std::atoi(argv[4]);
  for (int r=0;r<300;++r) {
    int residue=0;
    Digits target{};
    if (!(fitted>>residue) || residue!=r) return 4;
    for (int i=5;i>=0;--i) fitted>>target[i].slope;
    for (int i=5;i>=0;--i) fitted>>target[i].offset;
    if (!fitted) return 4;
    if (r<first || r>last) continue;
    const Affine H{300,r};
    const auto rows=radix_rows(r,sixth);
    const auto weights=prefix<Wide>(H.at(cutoff),sixth);
    for (bool full : {true,false}) {
      const Affine top=target[5]-one*(full ? 1 : 0);
      std::vector<Box> boxes;
      const Digits cap=full ? below_weight(rows,5) : predecessor(rows,target);
      canonical_boxes(rows,dim-1,cap,{},boxes);
      size_t total=0;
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
        total+=cover.nodes.size();
        certificates<<"B "<<r<<' '<<full<<' '<<i<<' '<<top.slope<<' '<<top.offset;
        for (Affine a : box.low) certificates<<' '<<a.slope<<' '<<a.offset;
        for (Affine a : box.high) certificates<<' '<<a.slope<<' '<<a.offset;
        certificates<<'\n';
        for (const Node &node : cover.nodes) {
          if (node.kind==Node::impossible) {
            certificates<<"X\n";
          } else if (node.kind==Node::branch) {
            certificates<<"C "<<node.cut.mask<<' '<<node.cut.lower<<' '
                        <<node.cut.bound.slope<<' '<<node.cut.bound.offset<<'\n';
          } else {
            const auto &w=candidates[node.witness];
            certificates<<"W "<<w.copies;
            for (Int k : w.carries) certificates<<' '<<k;
            certificates<<'\n';
          }
        }
      }
      std::cout<<r<<' '<<full<<' '<<boxes.size()<<' '<<total<<'\n'<<std::flush;
    }
  }
}
#endif
