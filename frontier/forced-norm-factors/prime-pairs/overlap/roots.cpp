// Check the union of nonzero-square residue classes against progression indices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Word = std::uint64_t;
constexpr unsigned span = 128;

unsigned residue(const std::string& decimal, unsigned p) {
    unsigned n = 0;
    for (char c : decimal) n = (10*n + c-'0') % p;
    return n;
}
struct Table { unsigned prime; std::vector<Word> keep; };
int main() {
    std::string first, stride;
    Word count, total = 0;
    int rows = 0;
    while (std::cin >> first >> stride >> count) {
        std::vector<Table> tables;
        for (unsigned p = 41; p <= 199; p += 2) {
            bool prime = true;
            for (unsigned j=2; j*j<=p; ++j) if (!(p%j)) prime = false;
            if (!prime) continue;
            std::vector<bool> square(p);
            for (unsigned x=1; x<p; ++x) square[x*x%p] = true;
            unsigned a=residue(first, p), b=residue(stride, p);
            std::vector<Word> keep(p+span);
            for (unsigned w=0; w<p; ++w)
                for (unsigned bit=0; bit<64; ++bit) {
                    unsigned q = (a + ((64*w+bit)%p)*b)%p;
                    if (!square[(p-q)%p]) keep[w] |= Word{1}<<bit;
                }
            for (unsigned w=p; w<p+span; ++w) keep[w]=keep[w%p];
            tables.push_back({p,keep});
        }
        const Word words=(count+63)/64;
        Word left=0;
        for (Word start=0;start<words;start+=span) {
            std::array<Word,span> batch;
            batch.fill(~Word{0});
            unsigned n=std::min<Word>(words-start,span);
            if (start+n==words && count%64) batch[n-1]=(Word{1}<<(count%64))-1;
            for (const auto& t:tables) {
                const Word* mask=t.keep.data() + (start%t.prime);
                for (unsigned k=0;k<n;++k) batch[k]&=mask[k];
            }
            for (unsigned k=0;k<n;++k) left+=__builtin_popcountll(batch[k]);
        }
        std::cout << "count="<<count<<" survivors_through_199="<<left<<"\n";
        if (left) return 1;
        total+=count;
        ++rows;
    }
    return rows==5 && total==3432245699ull ? 0 : 2;
}
