// Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
// Exhaustive reserve computations for 7 inputs and 13 T gates. See REPORT.md.
// A tile covers parameters that fail the good-symbol test at one site.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Bits = std::uint64_t;
using Indices = std::vector<int>;
using Masks = std::vector<Bits>;
using Nine = std::array<int,9>;
using Profile = std::array<Bits,64>;
using Map = std::array<int,64>;
constexpr int maxSites = 714;  // 651 planes and 63 lines in binary dimension six
using Perm = std::array<std::uint16_t,maxSites>;

int pop(Bits s) { return __builtin_popcountll(s); }
int first(Bits s) { return __builtin_ctzll(s); } // only for s != 0

struct Site {
    int a, b, wedge = 0;
    Bits points;
    std::array<Bits,4> tile{};
    Site(int x, int y) : a(x), b(y), points(Bits(1)<<a) {
        if (b) points |= (Bits(1)<<b) | (Bits(1)<<(a^b));
        for (int v=0; v<64; ++v)
            tile[__builtin_parity(v&a)+2*__builtin_parity(v&b)] |= Bits(1)<<v;
        int pos=0;
        for (int i=0; i<6; ++i) for (int j=i+1; j<6; ++j)
            wedge |= ((((a>>i)&(b>>j)) ^ ((a>>j)&(b>>i))) & 1) << (pos++);
    }
    Bits ann() const { return tile[0] & ~Bits(1); } // nonzero annihilator vectors
};

int wedgeRank(int w) {
    int rows[6]{}, pivots[6]{}, rank=0;
    for (int i=0; i<6; ++i) for (int j=i+1; j<6; ++j) {
        if (w&1) { rows[i] |= 1<<j; rows[j] |= 1<<i; }
        w >>= 1;
    }
    for (int x : rows) while (x) {
        int i=first(x);
        if (!pivots[i]) { pivots[i]=x; ++rank; break; }
        x ^= pivots[i];
    }
    return rank;
}

// The partial maps f,g are inverse linear maps on their current domains.
// When x is new, the new coset is disjoint from the old domain. Revisiting
// a newly filled entry simply recovers the original entry by adding x again.
bool extend(int x, int y, Map& f, Map& g) {
    if (f[x]>=0) return f[x]==y;
    if (g[y]>=0) return false;
    for (int i=0; i<64; ++i) if (f[i]>=0) {
        int j=f[i]^y;
        f[i^x]=j; g[j]=i^x;
    }
    return true;
}

struct Search {
    int anchor, length;
    std::vector<Site> sites;
    int index[64][64]{}, image[64]{}, word[10]{};
    std::vector<Perm> group;
    std::array<std::uint64_t,11> visits{};
    std::map<Profile,std::vector<std::pair<Nine,Profile>>> classes;
    std::uint64_t distinct=0, rankFour=0, completions=0;

    // Normalize an independent pair or triple to consecutive coordinate
    // planes. Act by the block stabilizer and optionally permute all three
    // blocks. For a pair no block permutation is needed.
    void generate(int len) {
        if (len==64) {
            std::array<int,3> blocks{0,1,2};
            do {
                int rename[64]{};
                for (int x=0; x<64; ++x) for (int i=0; i<3; ++i)
                    rename[x] |= ((image[x]>>(2*i))&3) << (2*blocks[i]);
                Perm p{};
                for (int j=0; j<int(sites.size()); ++j)
                    p[j]=index[rename[sites[j].a]][rename[sites[j].b]];
                group.push_back(p);
            } while (anchor==3 && std::next_permutation(blocks.begin(),blocks.end()));
            return;
        }
        for (int x=1; x<64; ++x) {
            if (len<(1<<(2*anchor)) && (x & ~(3<<(2*(first(len)/2))))) continue;
            if (std::find(image,image+len,x)!=image+len) continue;
            for (int y=0; y<len; ++y) image[len+y]=image[y]^x;
            generate(2*len);
        }
    }

    Search(int fixed, int count) : anchor(fixed), length(count) {
        for (int a=1; a<64; ++a) for (int b=a+1; b<64; ++b)
            if (b<(a^b)) sites.emplace_back(a,b);
        if (length==9) for (int a=1; a<64; ++a) sites.emplace_back(a,0);
        Bits base=0;
        for (int i=0; i<anchor; ++i) for (int j=1; j<=3; ++j) base |= Bits(1)<<(j<<(2*i));
        auto key=[&](const Site& s) { return std::array<int,3>{-pop(s.points&base),s.a,s.b}; };
        std::sort(sites.begin(),sites.end(),[&](const Site& a,const Site& b) {return key(a)<key(b);});
        for (int i=0; i<int(sites.size()); ++i) {
            const auto& s=sites[i];
            if (!s.b) { index[s.a][0]=i; continue; }
            for (int u : {s.a,s.b,s.a^s.b}) for (int v : {s.a,s.b,s.a^s.b})
                if (u!=v) index[u][v]=i;
        }
        for (int i=0; i<anchor; ++i) word[i]=index[1<<(2*i)][2<<(2*i)];
        generate(1);
        if (group.size()!=(anchor==2 ? 55296u : 1296u)) throw std::logic_error("stabilizer");
    }

    bool triple(int a,int b,int c) const {
        return !(sites[a].ann() & sites[b].ann() & sites[c].ann());
    }

    // For a still uncovered set of r+1 points and r sites to go, any
    // available tile hitting two points finishes the problem. Thus every
    // remaining plane must separate every pair of that set.
    Bits forbidden(const Masks& masks,int r) const {
        Bits s=0;
        for (Bits m : masks) if (pop(m)==r+1) {
            while (m) {
                int x=first(m); m &= m-1;
                for (Bits a=m; a; a&=a-1) s |= Bits(1)<<(x^first(a));
            }
        }
        return s;
    }

    bool stillOpen(const Masks& masks,int j,int r,Masks& out) const {
        out.clear();
        for (Bits m : masks) for (Bits tile : sites[j].tile) {
            Bits x=m & ~tile;
            if (pop(x)<=r) return false; // one site per remaining point
            if (x!=m) out.push_back(x);  // hitting nothing is dominated
        }
        return true;
    }

    bool covered(const Nine& row,int i=0,Bits left=~Bits(0)) const {
        if (pop(left)<=9-i) return true;
        if (i==9) return false;
        for (Bits tile : sites[row[i]].tile) {
            if (tile && covered(row,i+1,left & ~tile)) return true;
            if (i==0) break; // translate the first tile to zero
        }
        return false;
    }

    // Bucket signatures only reject proposed isomorphisms. Every merged
    // pair has a checked linear bijection and a bijection of the nine sites.
    bool same(const Nine& a,const Nine& b,const Profile& p,const Profile& q,
              const Map& f,const Map& g,int pos=0,int used=0) const {
        if (pos==9) return true;
        const auto& u=sites[a[pos]];
        for (int j=0; j<9; ++j) if (!(used>>j&1)) {
            const auto& v=sites[b[j]];
            if (bool(u.b)!=bool(v.b)) continue;
            for (Bits xx=v.points; xx; xx&=xx-1) {
                int x=first(xx); Map f1=f,g1=g;
                if (p[u.a]!=q[x] || !extend(u.a,x,f1,g1)) continue;
                if (!u.b && same(a,b,p,q,f1,g1,pos+1,used|(1<<j))) return true;
                for (Bits yy=v.points^(Bits(1)<<x); yy; yy&=yy-1) {
                    int y=first(yy); Map f2=f1,g2=g1;
                    if (p[u.b]==q[y] && extend(u.b,y,f2,g2) &&
                        same(a,b,p,q,f2,g2,pos+1,used|(1<<j))) return true;
                }
            }
        }
        return false;
    }

    void complete(const Nine& row,int w) {
        Indices opts,planes;
        for (int j=0; j<maxSites; ++j) {
            bool skip=false;
            for (int a=0; a<9 && !skip; ++a) for (int b=a+1; b<9 && !skip; ++b)
                skip=triple(row[a],row[b],j);
            if (skip) continue;
            opts.push_back(j);
            if (sites[j].b) planes.push_back(j);
        }
        static bool compatible[maxSites][maxSites];
        static std::vector<std::pair<int,int>> buckets[32768];
        for (int a : opts) for (int b : opts) if (a<=b) {
            bool ok=true;
            for (int j : row) if (triple(a,b,j)) { ok=false; break; }
            compatible[a][b]=compatible[b][a]=ok;
            if (ok) buckets[sites[a].wedge ^ sites[b].wedge].emplace_back(a,b);
        }
        int exchange[maxSites][9]{};
        for (int a : planes) for (int b : planes) {
            if (a>=b || (sites[a].points & sites[b].points) || !compatible[a][b]) continue;
            for (auto [c,d] : buckets[w ^ sites[a].wedge ^ sites[b].wedge]) {
                if (!compatible[a][c] || !compatible[a][d] || !compatible[b][c] ||
                    !compatible[b][d]) continue;
                if (sites[a].ann() & sites[b].ann() & sites[c].ann() & sites[d].ann()) continue;
                if (triple(a,b,c) || triple(a,b,d) || triple(a,c,d) || triple(b,c,d)) continue;
                ++completions;
                int reserve[4]{a,b,c,d};
                bool ok=false;
                for (int x=3; x>=0 && !ok; --x) {
                    int j=reserve[x];
                    Bits annihilator=~Bits(0);
                    for (int y=0; y<4; ++y) if (y!=x) annihilator &= sites[reserve[y]].ann();
                    for (int i=0; i<9 && !ok; ++i) {
                        if (sites[row[i]].ann() & annihilator) continue;
                        int& cache=exchange[j][i];
                        if (!cache) {
                            Nine other=row; other[i]=j;
                            cache=covered(other) ? 1 : -1;
                        }
                        ok=cache==1;
                    }
                }
                if (!ok) throw std::runtime_error("no one-site exchange");
            }
        }
        for (int a : opts) for (int b : opts) if (a<=b) buckets[sites[a].wedge ^ sites[b].wedge].clear();
    }

    void checkNine() {
        Nine row{}; std::copy_n(word,9,row.begin());
        int count[64]{},w=0;
        for (int j : row) {
            w ^= sites[j].wedge;
            for (Bits v=sites[j].tile[0]; v; v&=v-1) ++count[first(v)];
        }
        Profile p{};
        for (int x=1; x<64; ++x) for (int y=1; y<64; ++y)
            if (__builtin_parity(x&y)) p[x]+=Bits(1)<<(6*count[y]);
        Profile key=p; std::sort(key.begin(),key.end());
        auto& bucket=classes[key];
        Map f; f.fill(-1); f[0]=0;
        for (const auto& b : bucket) if (same(row,b.first,p,b.second,f,f)) return;
        bucket.emplace_back(row,p); ++distinct;
        if (wedgeRank(w)!=4) return;
        ++rankFour;
        complete(row,w);
    }

    void visit(int pos,const Masks& masks,const Indices& opts,const Indices& stab) {
        ++visits[pos];
        if (pos==length) {
            if (length==10) throw std::runtime_error("uncovered ten-plane instance");
            checkNine(); return;
        }
        int r=length-pos;
        Bits ban=forbidden(masks,r);
        bool line=false;
        for (int j=0; j<pos; ++j) if (!sites[word[j]].b) line=true;
        Indices ready;
        for (int j : opts) {
            if ((sites[j].ann() & ban) || (line && !sites[j].b)) continue;
            bool skip=false;
            if (anchor==2) for (int x=0; x<pos && !skip; ++x)
                for (int y=x+1; y<pos && !skip; ++y) skip=triple(word[x],word[y],j);
            if (!skip) ready.push_back(j);
        }
        Masks out;
        for (auto it=ready.cbegin(); it!=ready.cend(); ++it) {
            int j=*it;
            bool least=true;
            if (stab.size()>1) for (int g : stab) if (group[g][j]<j) { least=false; break; }
            if (!least || !stillOpen(masks,j,r-1,out)) continue;
            word[pos]=j;
            Indices rest(it,ready.cend());
            if (stab.size()==1) visit(pos+1,out,rest,stab);
            else {
                Indices fixed;
                for (int g : stab) if (group[g][j]==j) fixed.push_back(g);
                visit(pos+1,out,rest,fixed);
            }
        }
    }

    void run() {
        Indices stab(group.size()),opts(sites.size());
        std::iota(stab.begin(),stab.end(),0); std::iota(opts.begin(),opts.end(),0);
        Bits left=~Bits(0);
        // Independent anchor planes admit simultaneous centering by translation.
        for (int i=0; i<anchor; ++i) left &= ~sites[word[i]].tile[0];
        visit(anchor,{left},opts,stab);
        std::cout << "sites=" << length << " anchor=" << anchor << " prefixes=";
        for (int i=anchor; i<=length; ++i) std::cout << (i==anchor ? "" : ",") << visits[i];
        if (length==9) std::cout << " classes=" << distinct << " rank4=" << rankFour
                                << " exchanges=" << completions;
        std::cout << " unresolved=0" << std::endl;
    }
};
} // namespace

int main() {
    Search(3,10).run();
    Search(2,10).run();
    Search(2,9).run();
}
