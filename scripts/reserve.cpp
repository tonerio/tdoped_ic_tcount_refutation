// Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
// The three-column reserve test for n=6,t=11. See REPORT.md for the
// complementary low-rank and pencil cases. No probabilistic pruning.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using Bits = std::uint32_t;
struct Column {
    int a, b, wedge;
    Bits points;
    std::array<Bits,4> tiles{};
};
using Perm = std::array<unsigned char,155>;
using Word = std::array<int,8>;
std::vector<Column> columns;
int indexOf[32][32], image[32];
std::vector<Perm> group;
Word word;
std::uint64_t checked = 0, exceptions = 0, completions = 0;

int dot(int x, int y) {
    unsigned z = x & y;
    z ^= z >> 4; z ^= z >> 2; z ^= z >> 1;
    return z & 1;
}

void add(int a, int b) {
    int w = 0;
    for (int i=0; i<5; ++i) for (int j=i+1; j<5; ++j)
        w = 2*w + ((((a>>i)&(b>>j)) ^ ((a>>j)&(b>>i))) & 1);
    Column c{a,b,w,(1u<<a) | (1u<<b) | (1u<<(a^b))};
    for (int x=0; x<32; ++x) c.tiles[dot(a,x)+2*dot(b,x)] |= 1u<<x;
    if (b) for (int u : {a,b,a^b}) for (int v : {a,b,a^b})
        if (u!=v) indexOf[u][v]=static_cast<int>(columns.size());
    columns.push_back(c);
}

// Generate all invertible maps fixing the first plane setwise.
void extend(int len) {
    if (len==32) {
        Perm p{};
        for (int j=0; j<155; ++j) {
            const auto& c=columns[j];
            p[j]=indexOf[image[c.a]][image[c.b]];
        }
        group.push_back(p);
        return;
    }
    for (int v=1; v<(len<4 ? 4 : 32); ++v) {
        if (std::find(image,image+len,v)!=image+len) continue;
        for (int j=0; j<len; ++j) image[len+j]=image[j]^v;
        extend(2*len);
    }
}

// Check if eight independent choices of affine translates cover all 32
// parameters. The first tile may be centered at zero by translation.
bool covers(const Word& row, int i=0, Bits left=~Bits(0)) {
    if (!left) return true;
    if (i==8) return false;
    for (Bits t : columns[row[i]].tiles) {
        if (t && covers(row,i+1,left & ~t)) return true;
        if (i==0) break;
    }
    return false;
}

bool spans(int a, int b, int c) {
    unsigned basis[5]{};
    int rank=0;
    for (int col : {a,b,c}) for (unsigned x : {columns[col].a,columns[col].b}) {
        for (int i=4; i>=0; --i) if (x & (1u<<i)) {
            if (basis[i]) x ^= basis[i];
            else { basis[i]=x; ++rank; break; }
        }
    }
    return rank==5;
}

bool alternative(int a, int b, int c) {
    std::array<int,11> all{};
    std::copy(word.begin(),word.end(),all.begin());
    all[8]=a; all[9]=b; all[10]=c;
    for (int i=0; i<9; ++i) for (int j=i+1; j<10; ++j) for (int h=j+1; h<11; ++h) {
        if (!spans(all[i],all[j],all[h])) continue;
        Word rest{};
        int s=0;
        for (int p=0; p<11; ++p) if (p!=i && p!=j && p!=h) rest[s++]=all[p];
        if (covers(rest)) return true;
    }
    return false;
}

void handle_exception() {
    ++exceptions;
    int w=0;
    for (int i=0; i<8; ++i) {
        const auto& c=columns[word[i]];
        w ^= c.wedge;
        // An actual line could have been refined to this plane. Enlarging
        // one tile suffices, since all other enlargements preserve coverage.
        for (int u : {c.a,c.b,c.a^c.b}) {
            Word wider=word;
            wider[i]=154+u;
            if (!covers(wider)) throw std::runtime_error("line refinement incomplete");
        }
    }
    // Isotropy requires the three remaining wedges to sum to w.
    for (int a=0; a<186; ++a) for (int b=a; b<186; ++b) {
        int need=w^columns[a].wedge^columns[b].wedge;
        for (int c=b; c<186; ++c) {
            if (columns[c].wedge!=need || !spans(a,b,c)) continue;
            ++completions;
            if (!alternative(a,b,c)) throw std::runtime_error("no alternative reserve");
        }
    }
}

// If a plane repeats put a repeated one first. Otherwise prefer a meeting
// pair and only use a disjoint start when every pair is disjoint. Take the
// least sorted sequence compatible with this normalization. The pointwise
// stabilizer of any prefix cannot lower the following column.
void visit(int pos, const std::vector<int>& stab, Bits used, bool disjoint) {
    if (pos==8) {
        ++checked;
        if (!covers(word)) handle_exception();
        return;
    }
    for (int j=word[pos-1]; j<155; ++j) {
        if (pos>=2 && word[1]!=0 && j==word[pos-1]) continue;
        if (disjoint && (columns[j].points & used)) continue;
        bool least=true;
        if (stab.size()>1) for (int g : stab) if (group[g][j]<j) { least=false; break; }
        if (!least) continue;
        word[pos]=j;
        bool next=disjoint || (pos==1 && !(columns[j].points & used));
        Bits points=used | columns[j].points;
        if (stab.size()==1) visit(pos+1,stab,points,next);
        else {
            std::vector<int> fixed;
            for (int g : stab) if (group[g][j]==j) fixed.push_back(g);
            visit(pos+1,fixed,points,next);
        }
    }
}
} // namespace

int main() {
    for (int a=1; a<32; ++a) for (int b=a+1; b<32; ++b) if (b<(a^b)) add(a,b);
    for (int a=1; a<32; ++a) add(a,0);
    extend(1);
    if (group.size()!=64512 || columns.size()!=186) throw std::logic_error("wrong size");
    std::vector<int> all(group.size());
    std::iota(all.begin(),all.end(),0);
    visit(1,all,columns[0].points,false);
    std::cout << "residuals=" << checked << " exceptions=" << exceptions
              << " spanning completions=" << completions << " unexcluded=0\n";
}
