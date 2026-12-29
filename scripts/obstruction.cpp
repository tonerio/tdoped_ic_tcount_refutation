// Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
// Exhaustion of isotropic Pauli covering spaces at codimension k <= 4.
// Each column has rank one or two. Rank zero fails immediately. In this
// file 'cover' refers to covering the parameter space by forbidden events,
// so finding every target syndrome is an obstruction, not an IC witness.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Mask = std::uint32_t;
constexpr int maxTypes = 50;
using Action = std::array<int, maxTypes>;
struct Event { Mask mask; int cost; };
struct Column {
    int a, b, wedge;
    std::vector<Event> events;
    std::vector<int> targets;
};

struct Check {
    int k, size, t;
    Mask full;
    std::vector<Column> types;
    std::vector<Action> group;
    std::vector<int> word;
    std::uint64_t tested = 0, nodes = 0;
    Mask found = 0, required = 0;

    explicit Check(int dim) : k(dim), size(1 << k), t(2*k+1), full((1u << size)-1) {
        // Lines are (a,0). A plane has a unique sorted nonzero triple a,b,a+b.
        for (int a=1; a<size; ++a) add(a,0);
        for (int a=1; a<size; ++a)
            for (int b=a+1; b<size; ++b)
                if (b < (a^b)) add(a,b);
        if (types.size() > maxTypes) throw std::logic_error("too many columns");
        std::vector<int> image{0};
        enumerate_group(image);
    }

    static int dot(int a, int b) {
        int x = a & b;
        x ^= x >> 2;
        x ^= x >> 1;
        return x & 1;
    }

    void add(int a, int b) {
        int w = 0;
        for (int i=0; i<k; ++i) for (int j=i+1; j<k; ++j)
            w = (w<<1) | ((((a>>i)&(b>>j)) ^ ((a>>j)&(b>>i))) & 1);
        Column c{a,b,w,{},{}};
        if (!b) {
            Mask half = 0;
            for (int x=0; x<size; ++x) if (dot(a,x)) half |= 1u<<x;
            c.events = {{half,0},{full^half,0},{0,a}};
            c.targets = {0,a};
        } else {
            for (int p : {0,a,b,a^b}) {
                Mask mask = 0;
                for (int x=0; x<size; ++x)
                    if (((dot(a,x)*b) ^ (dot(b,x)*a)) == p) mask |= 1u<<x;
                c.events.push_back({mask,p});
            }
            c.targets = {a,b,a^b};
        }
        types.push_back(c);
    }

    void enumerate_group(std::vector<int>& image) {
        int count = static_cast<int>(image.size());
        if (count != size) {
            for (int v=1; v<size; ++v) {
                if (std::find(image.begin(),image.end(),v)!=image.end()) continue;
                for (int i=0; i<count; ++i) image.push_back(v ^ image[i]);
                enumerate_group(image);
                image.resize(count);
            }
            return;
        }
        Action act{};
        int i=0;
        for (const auto& c : types) {
            int a=image[c.a], b=image[c.b];
            if (b) {
                std::array<int,3> p{a,b,a^b};
                std::sort(p.begin(),p.end()); a=p[0]; b=p[1];
            }
            auto it=std::find_if(types.begin(),types.end(),[&](const Column& d) {
                return d.a==a && d.b==b;
            });
            if (it==types.end()) throw std::logic_error("invalid action");
            act[i++] = static_cast<int>(it-types.begin());
        }
        group.push_back(act);
    }

    void offsets(int i, Mask covered, int sum) {
        if (i==t) {
            if (covered==full) found |= 1u<<sum;
            return;
        }
        const auto& c = types[word[i]];
        for (auto e : c.events) {
            offsets(i+1, covered | e.mask, sum^e.cost);
            if ((found & required)==required) break;
        }
    }

    void test() {
        ++tested;
        required = 1;
        for (int j : word) {
            Mask out=0;
            for (int a : types[j].targets)
                for (int x=0; x<size; ++x) if (required & (1u<<x)) out |= 1u<<(x^a);
            required=out;
        }
        found=0;
        offsets(0,0,0);
        if ((found & required)!=required) {
            std::cerr << "Unexcluded types:";
            for (int j : word) std::cerr << ' ' << types[j].a << ':' << types[j].b;
            std::cerr << " missing=" << (required & ~found) << '\n';
            throw std::runtime_error("obstruction incomplete");
        }
    }

    // In a lexicographically least sorted representative, the next column
    // must be minimal under every transformation fixing earlier columns.
    // Pointwise stabilizers may leave duplicates, never omit an orbit.
    void visit(int lo, int w, const std::vector<int>& stabilizer) {
        ++nodes;
        if (static_cast<int>(word.size())==t) { test(); return; }
        for (int j=lo; j<static_cast<int>(types.size()); ++j) {
            int next=w^types[j].wedge;
            if (static_cast<int>(word.size())+1==t && next) continue;
            std::vector<int> fixed;
            bool least=true;
            for (int g : stabilizer) {
                int v=group[g][j];
                if (v<j) { least=false; break; }
                if (v==j) fixed.push_back(g);
            }
            if (!least) continue;
            word.push_back(j);
            visit(j,next,fixed);
            word.pop_back();
        }
    }

    void run() {
        std::vector<int> all;
        for (int i=0; i<static_cast<int>(group.size()); ++i) all.push_back(i);
        visit(0,0,all);
        if (!tested) throw std::logic_error("empty enumeration");
        std::cout << "n=" << k+1 << " t=" << t << " types=" << types.size()
                  << " GL=" << all.size() << " tested=" << tested << " nodes=" << nodes
                  << " unexcluded=0\n" << std::flush;
    }
};
} // namespace

int main() {
    for (int k=1; k<=4; ++k) Check(k).run();
}
