// Independent replay of the contiguous census. Count down from the upper
// endpoint, lift mixed-radix digits, and mark rejections using Euler's criterion.
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>

using Word = std::uint64_t;
using Big = unsigned __int128;
constexpr unsigned words = 13;
constexpr Word step = 8ULL*3*5*7*11*13*17*19*23*29*31*37*41;
constexpr Big top = Big{258843}*step;
constexpr Big bottom = top-Big{832}*step;
using Block = std::array<Word,words>;

std::string print_big(Big n) {
    return n<10 ? std::to_string(unsigned(n)) : print_big(n/10)+char('0'+n%10);
}

unsigned power(unsigned b, unsigned e, unsigned p) {
    unsigned v=1;
    while (e) {
        if (e&1) v=v*b%p;
        e/=2;
        b=b*b%p;
    }
    return v;
}

bool nonresidue(unsigned x, unsigned p) { return power(x,(p-1)/2,p)==p-1; }

bool prime(unsigned n) {
    for (unsigned d=2; d*d<=n; ++d) if (n%d==0) return false;
    return n>=2;
}

constexpr std::array sieve_primes{193,191,181,179,173,167,163,157,151,149,139,137,
    131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43};
constexpr std::array lift_primes{17,19,23,29,31,37,41};
constexpr unsigned prefix=8*3*5*7*11*13;

struct Replay {
    std::array<std::array<Block,193>,sieve_primes.size()> reject{};
    std::array<std::array<std::array<Word,20>,41>,lift_primes.size()> increments{};
    Word rows=0, candidates=0, unresolved=0;

    Replay() {
        unsigned high=691;
        Big bound=4;
        for (int i=0;i<7;++i) bound*=high;
        if (!(bound<bottom && bottom<=Big{314}*1000000000000000000ULL &&
              top>Big{315}*1000000000000000000ULL)) std::abort();
        for (unsigned i=0; i<sieve_primes.size(); ++i) {
            unsigned p=sieve_primes[i];
            std::array<bool,193> discard{};
            for (unsigned j=0;j<p;++j) discard[j]=!nonresidue(j,p);
            for (unsigned r=0;r<p;++r)
                for (unsigned k=0;k<words*64;++k) {
                    unsigned symbol_arg=(r+p-unsigned(top%p)+k*unsigned(step%p))%p;
                    if (discard[symbol_arg]) reject[i][r][k/64] |= Word{1}<<(k%64);
                }
        }
        Word m=prefix;
        for (unsigned i=0;i<lift_primes.size();++i) {
            unsigned p=lift_primes[i];
            for (unsigned r=0;r<p;++r) {
                unsigned count=0;
                for (unsigned digit=0;digit<p;++digit)
                    if (nonresidue((r+digit*m)%p,p))
                        increments[i][r][count++]=m*digit;
                if (count!=(p-1)/2) std::abort();
            }
            m*=p;
        }
        if (m!=step) std::abort();
    }

    void survivors(Word r,const Block& discarded) {
        for (unsigned j=0;j<words;++j) {
            Word live=~discarded[j];
            while (live) {
                unsigned k=64*j+std::countr_zero(live);
                live &= live-1;
                Big q=top-r-Big{k}*step;
                ++candidates;
                unsigned p=197;
                for (;p<=691;++p)
                    if (prime(p) && !nonresidue((p-unsigned(q%p))%p,p)) break;
                if (p>691) { p=0; ++unresolved; }
                std::printf("candidate %s %u\n",print_big(q).c_str(),p);
            }
        }
    }

    template<unsigned I> void mark(Word r,Block& rejected) {
        const auto& table=reject[I][r%sieve_primes[I]];
        for (unsigned w=0;w<words;++w) rejected[w]|=table[w];
        if constexpr (I>=7 && I%3==1) {
            Word common=~Word{0};
            for (auto word:rejected) common &= word;
            if (common==~Word{0}) return;
        }
        if constexpr (I+1==sieve_primes.size()) survivors(r,rejected);
        else mark<I+1>(r,rejected);
    }

    template<unsigned I> void lift(Word r) {
        if constexpr (I==lift_primes.size()) {
            ++rows;
            Block rejected=reject[0][r%sieve_primes[0]];
            mark<1>(r,rejected);
        } else {
            constexpr unsigned p=lift_primes[I];
            const auto& allowed=increments[I][r%p];
            for (unsigned j=0;j<(p-1)/2;++j) lift<I+1>(r+allowed[j]);
        }
    }
};

int main(int argc,char** argv) {
    // One of 180 seeds or a contiguous group of them.
    if (argc!=3) return 2;
    char *a=nullptr,*b=nullptr;
    long start=std::strtol(argv[1],&a,10), stop=std::strtol(argv[2],&b,10);
    if (*a || *b || start<0 || stop<=start || stop>180) return 2;
    Replay check;
    unsigned index=0;
    for (unsigned r=5;r<prefix;r+=8) {
        bool valid=true;
        for (unsigned p : {3,5,7,11,13}) if (!nonresidue(r%p,p)) valid=false;
        if (valid) {
            if (start<=index && index<stop) check.lift<0>(r);
            ++index;
        }
    }
    if (index!=180 || check.rows!=Word(stop-start)*(10777536000ULL/180)) return 1;
    std::printf("seeds=[%ld,%ld) rows=%llu through193=%llu unresolved=%llu\n",start,stop,
        (unsigned long long)check.rows,(unsigned long long)check.candidates,
        (unsigned long long)check.unresolved);
    return check.unresolved ? 1 : 0;
}
