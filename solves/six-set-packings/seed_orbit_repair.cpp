// Repair a 100-word family while preserving the order-six action of the known 99-word code.
#define PACKING_ORBIT_LIBRARY
#include "seed_orbits.cpp"
#include <random>
#include <unordered_map>

struct Family{
    Word word=0;
    int length=0, size=0;
    std::array<int,15> ids{};
};

struct Repair {
    const OrbitSystem &sys;
    std::array<std::vector<Family>,7> shortOrbits;
    std::vector<Family> original, current, saved;
    std::array<int,320> used{}, penalty{};
    std::vector<std::unordered_map<Word,int>> tabu;
    std::mt19937 random;
    int score=0, best=999;
    Repair(const OrbitSystem &s,unsigned seed):sys(s),random(seed){
        std::set<int> read;
        for(auto [w,id]:sys.old)if(read.insert(id).second)original.push_back(make(w));
        for(int length:{1,2,3}){
            std::vector<Word> cycles;
            Word done=0;
            for(int x=0;x<58;++x)if(!(done>>x&1)){
                Word cur=Word(1)<<x,group=0;
                do{group|=cur;for(int k=0;k<length;++k)cur=sys.shift(cur);}while(!(group&cur));
                done|=group;cycles.push_back(group);
            }
            auto visit=[&](auto &self,Word set,size_t j,int size)->void{
                if(size==6){
                    Family candidate=make(set);
                    if(candidate.length==length && candidate.word==set)shortOrbits[length].push_back(candidate);
                    return;
                }
                for(;j<cycles.size();++j){
                    int next=size+std::popcount(cycles[j]);
                    if(next<=6)self(self,set|cycles[j],j+1,next);
                }
            };
            visit(visit,0,0,0);
        }
    }
    int pick(int n){if(n<1)throw std::logic_error("empty selection");return std::uniform_int_distribution<int>(0,n-1)(random);}
    Family make(Word w)const{
        Family f;Word least=w,t=sys.shift(w);int length=1;
        while(t!=w){
            if(std::popcount(t&w)>1)return f;
            if(t<least)least=t;
            t=sys.shift(t);++length;
        }
        f.word=least;f.length=length;
        for(Word a=w;a;a&=a-1)for(Word b=a&(a-1);b;b&=b-1)
            f.ids[f.size++]=sys.pairIndex[std::countr_zero(a)][std::countr_zero(b)];
        if(length<6){
            std::sort(f.ids.begin(),f.ids.end());
            f.size=std::unique(f.ids.begin(),f.ids.end())-f.ids.begin();
        }
        return f;
    }
    void add(const Family &f){for(int j=0;j<f.size;++j)score+=used[f.ids[j]]++>0;}
    void drop(const Family &f){for(int j=0;j<f.size;++j)score-=--used[f.ids[j]]>0;}
    void rebuild(){
        used.fill(0);score=0;
        for(const Family &f:current)add(f);
    }
    Family newLong(){
        for(;;){
            Word w=0;while(std::popcount(w)<6)w|=Word(1)<<pick(58);
            auto f=make(w);if(f.length==6)return f;
        }
    }
    void start(int mode){
        current=original;
        if(mode%4==0)current.push_back(shortOrbits[1][pick(shortOrbits[1].size())]);
        else if(mode%4<3){
            int length=mode%4;
            std::vector<int> candidates;
            for(int i=0;i<int(current.size());++i)if(current[i].length==length)candidates.push_back(i);
            int j=pick(shortOrbits[length+1].size());current[candidates[pick(candidates.size())]]=shortOrbits[length+1][j];
        }else {
            for(int size:{2,3}){
                std::vector<int> candidates;
                for(int i=0;i<int(current.size());++i)if(current[i].length==size)candidates.push_back(i);
                current.erase(current.begin()+candidates[pick(candidates.size())]);
            }
            current.push_back(newLong());
        }
        int total=0;for(const auto &f:current)total+=f.length;
        if(total!=100)throw std::logic_error("expected 100 rows");
        tabu.resize(current.size());penalty.fill(1);rebuild();
    }
    void write(const char *file)const{
        std::ofstream out(file);out<<"$BASE=16\n";
        int rows=0;
        for(auto f:current){
            Word x=f.word;
            do{out<<std::hex<<x<<'\n';++rows;x=sys.shift(x);}while(x!=f.word);
        }
        if(!out||rows!=100)throw std::logic_error("failed to write candidate");
    }
    int search(int steps,int &global,const char *file){
        int last=0;
        for(int step=1;step<=steps;++step){
            if(score<best){
                best=score;saved=current;last=step;
                if(score<global){global=score;write(file);}
                if(!best)return 0;
            }
            if(step-last>1700){
                current=saved;
                int edits=1+pick(4);
                for(int k=0;k<edits;++k){
                    int i=pick(current.size()),l=current[i].length;
                    current[i]=(l==6?newLong():shortOrbits[l][pick(shortOrbits[l].size())]);
                }
                rebuild();penalty.fill(1);last=step;
            }
            if(step%50==0)for(int i=0;i<sys.pairCount;++i)if(used[i]>1)++penalty[i];
            int minDelta=100000,which=-1,ties=0;
            Family choice;
            for(int i=0;i<int(current.size());++i){
                const auto old=current[i];
                int released=0;
                for(int j=0;j<old.size;++j){int id=old.ids[j];if(used[id]>1)released+=penalty[id];}
                if(!released)continue;
                drop(old);
                auto offer=[&](const Family &f){
                    if(f.word==old.word||f.length!=old.length)return;
                    int cost=-released;
                    for(int k=0;k<f.size;++k)if(used[f.ids[k]])cost+=penalty[f.ids[k]];
                    if(cost>minDelta)return;
                    auto it=tabu[i].find(f.word);
                    if(it!=tabu[i].end() && it->second>step)return;
                    if(cost<minDelta){minDelta=cost;ties=0;}
                    if(pick(++ties)==0){choice=f;which=i;}
                };
                if(old.length<6){
                    const auto &opts=shortOrbits[old.length];
                    if(opts.size()<80){for(const auto &f:opts)offer(f);}
                    else for(int k=0;k<80;++k)offer(opts[pick(opts.size())]);
                }else{
                    for(Word t=old.word;t;t&=t-1){
                        Word base=old.word^(t&-t);
                        for(int trial=0;trial<12;++trial){
                            int y=pick(58);if(old.word>>y&1)continue;
                            offer(make(base|(Word(1)<<y)));
                        }
                    }
                }
                add(old);
            }
            if(which<0)continue;
            tabu[which][current[which].word]=step+8+pick(27);
            drop(current[which]);current[which]=choice;add(choice);
        }
        if(score<best){best=score;if(best<global){global=best;write(file);}}
        return best;
    }
};
int main(int argc,char **argv){
    if(argc!=7)return 2;
    std::ifstream p(argv[1]),s(argv[2]);OrbitSystem sys(p,s);
    int global=1000,rounds=std::stoi(argv[3]),steps=std::stoi(argv[4]);unsigned seed=std::stoul(argv[5]);
    for(int k=0;k<rounds;++k){
        Repair r(sys,seed+k);r.start(k);int best=r.search(steps,global,argv[6]);
        std::cout<<k+1<<" best repeated pair orbits "<<best<<" global "<<global<<std::endl;
        if(!global)break;
    }
}
