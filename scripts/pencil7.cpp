// Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
// Complementary small-dimension and common-line checks for n=7.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using U = std::uint32_t;
using Projection = std::array<int,32>;

struct FourSpace {
    std::vector<std::array<U,4>> planes;
    int index[7]{};
    int tested=0;

    bool cover(int pos,U left) const {
        if (__builtin_popcount(left)<=7-pos) return true;
        if (pos==7) return false;
        for (U tile : planes[index[pos]]) if (cover(pos+1,left & ~tile)) return true;
        return false;
    }
    void visit(int pos,int start) {
        if (pos==7) {
            ++tested;
            if (!cover(1,65535u & ~planes[0][0])) throw std::runtime_error("four-space failure");
            return;
        }
        for (int i=start; i<35; ++i) { index[pos]=i; visit(pos+1,i); }
    }
    void run() {
        for (int a=1; a<16; ++a) for (int b=a+1; b<16; ++b) if (b<(a^b)) {
            std::array<U,4> p{};
            for (int x=0; x<16; ++x) p[__builtin_parity(x&a)+2*__builtin_parity(x&b)] |= 1u<<x;
            planes.push_back(p);
        }
        if (planes.size()!=35) throw std::logic_error("wrong plane count");
        // Linear changes of basis and translation normalize the first tile.
        visit(1,0);
        std::cout << "four-space residuals=" << tested << '\n';
    }
};

struct Pencil {
    int r, m, d;
    int word[13]{};
    std::uint64_t tested=0, retries=0;
    std::vector<Projection> maps;

    Pencil(int rank,int remaining) : r(rank), m(remaining), d(std::min(r,m-3)) {}

    int rankOf(int mask) const {
        int pivots[5]{},rank=0;
        while (mask) {
            int x=word[__builtin_ctz(unsigned(mask))]; mask &= mask-1;
            while (x) {
                int i=__builtin_ctz(unsigned(x));
                if (!pivots[i]) { pivots[i]=x; ++rank; break; }
                x ^= pivots[i];
            }
        }
        return rank;
    }

    // Two disjoint nonempty zero sums suffice. A zero vector covers one
    // whole half, and a repeated pair gives a dependence of length two.
    // In either case more than d other vectors remain.
    bool split(int reserve,const Projection& f) const {
        int v[8]{},s=0;
        U seen=0;
        for (int i=0; i<r+m; ++i) if (!((reserve>>i)&1)) {
            int x=f[word[i]];
            if (!x || ((seen>>x)&1u)) return true;
            seen |= U(1)<<x; v[s++]=x;
        }
        int sums[256]{},deps[256]{},count=0;
        for (int x=1; x<(1<<s); ++x) {
            sums[x]=sums[x&(x-1)] ^ v[__builtin_ctz(unsigned(x))];
            if (!sums[x]) {
                for (int i=0; i<count; ++i) if (!(deps[i]&x)) return true;
                deps[count++]=x;
            }
        }
        return false;
    }

    bool changeBasis(const Projection& f) const {
        const int basis=(1<<r)-1;
        // Try one exchange first. The incoming vector must have a nonzero
        // coefficient at the outgoing basis vector.
        for (int i=0; i<r; ++i) for (int j=r; j<r+m; ++j)
            if (((word[j]>>i)&1) && split(basis^(1<<i)^(1<<j),f)) return true;
        for (int x=basis+1; x<(1<<(r+m)); ++x)
            if (__builtin_popcount(unsigned(x))==r && rankOf(x)==r && split(x,f)) return true;
        return false;
    }

    void visit(int i,int first,int sum) {
        if (i<r+m-1) {
            for (int a=first; a<(1<<r); ++a) { word[i]=a; visit(i+1,a,sum^a); }
            return;
        }
        if (sum<first) return;
        word[i]=sum; // isotropy fixes the last vector
        for (const auto& f : maps) {
            ++tested;
            if (split((1<<r)-1,f)) continue;
            ++retries;
            if (!changeBasis(f)) throw std::runtime_error("pencil failure");
        }
    }

    void run() {
        // Restrict by the leftover line sites. Only the first r-d dimensions
        // of the projection kernel are needed. Least coset representatives
        // are linear: they zero the highest pivot bits of a reduced basis.
        for (int a=0; a<(1<<r); ++a) for (int b=0; b<(1<<r); ++b) {
            if (r==d && (a||b)) continue;
            if (r==d+1 && (!a||b)) continue;
            if (r==d+2 && !(a>0 && a<b && b<(a^b))) continue;
            Projection f{};
            for (int x=0; x<(1<<r); ++x) f[x]=std::min({x,x^a,x^b,x^a^b});
            maps.push_back(f);
        }
        for (int i=0; i<r; ++i) word[i]=1<<i;
        visit(r,1,(1<<r)-1);
        std::cout << "rank=" << r << " residual=" << m << " projections=" << maps.size()
                  << " tested=" << tested << " basis_changes=" << retries << '\n';
    }
};
} // namespace

int main() {
    FourSpace().run();
    for (int m=6; m<=8; ++m) for (int r=1; r<=5; ++r) Pencil(r,m).run();
}
