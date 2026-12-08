#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <string>
#include <unordered_set>
#include <vector>

using U = uint64_t;
using Clock = std::chrono::steady_clock;
int pc(U x) { return __builtin_popcountll(x); }
int low(U x) { return __builtin_ctzll(x); }

// A bit at index S records the set S itself, including index zero.
std::vector<U> all_downsets(int n) {
    if (n == 0) return {0, 1};
    auto prev = all_downsets(n-1);
    std::vector<U> result;
    for (U a: prev) for (U c: prev)
        if ((c & ~a) == 0) result.push_back(a | (c << (1 << (n-1))));
    std::sort(result.begin(), result.end());
    if (std::adjacent_find(result.begin(), result.end()) != result.end()) std::abort();
    return result;
}

struct Representative { U a; int orbit; };
std::vector<Representative> representatives(const std::vector<U>& ds) {
    std::vector<std::array<int,32>> maps;
    std::array<int,5> perm{0,1,2,3,4};
    do {
        std::array<int,32> m{};
        for (int s=0;s<32;++s) for (int j=0;j<5;++j)
            if (s & (1<<j)) m[s] |= 1<<perm[j];
        maps.push_back(m);
    } while (std::next_permutation(perm.begin(),perm.end()));
    std::unordered_set<U> seen;
    std::vector<Representative> reps;
    for (U a: ds) if (!seen.count(a)) {
        std::unordered_set<U> orbit;
        for (auto& m: maps) {
            U b=0;
            for (U z=a;z;z&=z-1) b |= U(1)<<m[low(z)];
            orbit.insert(b);
            seen.insert(b);
        }
        reps.push_back({a,int(orbit.size())});
    }
    if (seen.size()!=ds.size()) std::abort();
    return reps;
}

// Every color is anchored at one face in a largest star.  A color's union
// determines exactly which remaining faces can be added to that color.
// Remaining singleton faces can be postponed: each has at least one free
// color because its degree is at most k, and different singletons are disjoint.
struct Solver {
    U family=0, todo=0, palette=0;
    U used[6]{};
    int unions[32]{}, assignment[64]{}, k=0, anchor=0;
    uint64_t nodes=0, limit=0;
    bool cutoff=false;
    U allowed(int face) const {
        U occupied=0;
        for (int p=face;p;p&=p-1) occupied |= used[low(p)];
        return palette & ~occupied;
    }
    bool search(U rem) {
        if (++nodes > limit) { cutoff=true; return false; }
        if (!rem) return true;
        int best=-1, minchoices=100, maxsize=-1;
        U choices=0;
        for (U z=rem;z;z&=z-1) {
            int f=low(z); U a=allowed(f); int count=pc(a), size=pc(f);
            if (!count) return false;
            if (count<minchoices || (count==minchoices && size>maxsize)) {
                best=f; minchoices=count; maxsize=size; choices=a;
            }
        }
        // Try the fullest compatible colors first (only a heuristic).
        std::array<int,32> candidates{}; int nc=0;
        for (U z=choices;z;z&=z-1) candidates[nc++]=low(z);
        std::sort(candidates.begin(),candidates.begin()+nc,[&](int a,int b){
            return pc(unions[a])>pc(unions[b]) ||
                (pc(unions[a])==pc(unions[b]) && a<b);
        });
        U seen_unions=0;
        for (int j=0;j<nc;++j) {
            int c=candidates[j], old=unions[c];
            if (seen_unions & (U(1)<<old)) continue;
            seen_unions |= U(1)<<old;
            U bit=U(1)<<c;
            for (int p=best;p;p&=p-1) used[low(p)] |= bit;
            unions[c] |= best; assignment[best]=c;
            if (search(rem ^ (U(1)<<best))) return true;
            assignment[best]=-1; unions[c]=old;
            for (int p=best;p;p&=p-1) used[low(p)] ^= bit;
            if (cutoff) return false;
        }
        return false;
    }
    int solve(U d, uint64_t node_limit) {
        family=d & ~U(1); limit=node_limit; nodes=0; cutoff=false;
        std::fill(assignment,assignment+64,-1);
        std::fill(used,used+6,0);
        std::fill(unions,unions+32,0);
        int degrees[6]{}; k=0; anchor=0; todo=0;
        for (U z=family;z;z&=z-1) {
            int f=low(z);
            for (int p=f;p;p&=p-1) ++degrees[low(p)];
        }
        for (int p=0;p<6;++p) if (degrees[p]>k) {k=degrees[p];anchor=p;}
        palette=(U(1)<<k)-1;
        int c=0;
        for (U z=family;z;z&=z-1) {
            int f=low(z);
            if (f & (1<<anchor)) {
                assignment[f]=c; unions[c]=f;
                for (int p=f;p;p&=p-1) used[low(p)] |= U(1)<<c;
                ++c;
            } else if (pc(f)>1) todo |= U(1)<<f;
        }
        if (c!=k) std::abort();
        if (!search(todo)) return cutoff ? 0 : -1;
        for (U z=family;z;z&=z-1) {
            int f=low(z);
            if (assignment[f]<0) {
                if (pc(f)!=1) std::abort();
                U a=allowed(f); if (!a) std::abort();
                int c=low(a); assignment[f]=c; unions[c] |= f;
                used[low(f)] |= U(1)<<c;
            }
        }
        // Independent final certificate check; does not use domains or unions.
        for (U z=family;z;z&=z-1) {
            int f=low(z), c=assignment[f];
            if (c<0 || c>=k) std::abort();
            for (U y=family & ((U(1)<<f)-1);y;y&=y-1) {
                int g=low(y);
                if (assignment[g]==c && (f&g)) std::abort();
            }
        }
        return 1;
    }
};

int main(int argc,char** argv) {
    uint64_t limit=argc>1 ? std::strtoull(argv[1],nullptr,10) : 100000;
    uint64_t max_cases=argc>2 ? std::strtoull(argv[2],nullptr,10) : 5000;
    std::string output=argc>3 ? argv[3] : "";
    auto start=Clock::now();
    auto ds=all_downsets(5);
    auto reps=representatives(ds);
    uint64_t weighted=0,cases=0;
    for (auto r: reps) for (U c: ds) if (!(c&~r.a)) {++cases;weighted+=r.orbit;}
    std::cout << "n5_downsets="<<ds.size()<<" n5_orbits="<<reps.size()
      <<" n6_representative_pairs="<<cases<<" weighted_n6_count="<<weighted<<std::endl;
    std::ofstream cert;
    if (!output.empty()) { cert.open(output); cert<<"family_hex,k,colors_in_ascending_face_order\n"; }
    uint64_t done=0,passed=0,unknown=0,failed=0,total_nodes=0,max_nodes=0,weighted_passed=0;
    Solver solver;
    for (auto r: reps) for (U c: ds) if (!(c&~r.a)) {
        if (max_cases && done>=max_cases) goto finish;
        U family = r.a | (c<<32);
        int status=solver.solve(family,limit);
        ++done; total_nodes+=solver.nodes; max_nodes=std::max(max_nodes,solver.nodes);
        if (status==1) {
            ++passed;weighted_passed+=r.orbit;
            if (cert) {
                cert<<std::hex<<family<<std::dec<<","<<solver.k<<",";
                bool first=true;
                for (U z=family&~U(1);z;z&=z-1) {
                    if (!first) cert<<' ';
                    first=false;
                    cert<<solver.assignment[low(z)];
                }
                cert<<'\n';
            }
        } else {
            if (status==0) ++unknown; else ++failed;
            std::cout<<(status==0?"CUTOFF":"NO_PARTITION")<<" family="<<std::hex<<family<<std::dec
                <<" faces="<<pc(family&~U(1))<<" k="<<solver.k<<" nodes="<<solver.nodes<<std::endl;
        }
        if (done%10000==0) {
            double seconds=std::chrono::duration<double>(Clock::now()-start).count();
            std::cout<<"PROGRESS cases="<<done<<" passed="<<passed<<" cutoff="<<unknown
                <<" failed="<<failed<<" nodes="<<total_nodes<<" seconds="<<seconds<<std::endl;
            if (cert) cert.flush();
        }
    }
    finish:
    double seconds=std::chrono::duration<double>(Clock::now()-start).count();
    std::cout<<"SUMMARY checked="<<done<<" of="<<cases<<" passed="<<passed
      <<" cutoff="<<unknown<<" failed="<<failed<<" weighted_passed="<<weighted_passed
      <<" nodes="<<total_nodes<<" max_nodes="<<max_nodes<<" seconds="<<seconds<<std::endl;
    return (unknown||failed) ? 2 : 0;
}
