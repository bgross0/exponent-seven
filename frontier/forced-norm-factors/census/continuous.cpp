// Contiguous search. Each admissible residue modulo 8*3*...*41 represents
// 832 consecutive wheel periods. Print every survivor through 193 and its witness.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
using U128 = unsigned __int128;
constexpr U64 wheel = 1217001054108840ULL;
constexpr U64 first_period = 258011;
constexpr std::size_t words = 13;
constexpr unsigned lanes = words * 64;
constexpr U128 first = U128{first_period} * wheel;
constexpr U128 last = first + U128{lanes} * wheel;
static_assert(first <= U128{314}*1000000000000000000ULL &&
              U128{315}*1000000000000000000ULL < last);

constexpr std::array filters{43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,
                              113,127,131,137,139,149,151,157,163,167,173,179,181,191,193};
using Mask = std::array<U64, words>;

std::string decimal(U128 n) {
    if (n < 10) return std::string(1, char('0' + n));
    return decimal(n/10) + char('0' + n%10);
}

unsigned argument(const char* str) {
    std::string s(str);
    unsigned n;
    auto [end, err] = std::from_chars(s.data(), s.data()+s.size(), n);
    if (err != std::errc{} || end != s.data()+s.size())
        throw std::invalid_argument("expected an unsigned integer");
    return n;
}

bool prime(unsigned p) {
    if (p < 2) return false;
    for (unsigned d=2; d*d<=p; ++d) if (p%d==0) return false;
    return true;
}

// Values of -q that are squares rule out q: zero makes q composite, and a
// nonzero square supplies a split prime. These tables are indexed by q.
std::vector<bool> inert(unsigned p) {
    std::vector<bool> keep(p,true);
    for (unsigned x=0; x<p; ++x) keep[(p - x*x%p)%p]=false;
    return keep;
}

struct WheelGroup {
    U64 modulus;
    std::vector<U64> values;
};

template<std::size_t N>
WheelGroup make_group(const std::array<int,N>& primes, U64 m, U64 residue) {
    std::vector<U64> values{residue};
    for (unsigned p : primes) {
        auto keep = inert(p);
        std::vector<U64> next;
        for (auto v : values)
            for (unsigned t=0; t<p; ++t)
                if (keep[(v+t*m)%p]) next.push_back(v+t*m);
        values=std::move(next);
        m*=p;
    }
    // Convert a group residue to its CRT summand. Multiplying by wheel/m
    // enforces zero in the other group.
    U64 other=wheel/m, inv=0;
    for (U64 i=1; i<m; ++i)
        if ((other*i)%m==1) { inv=i; break; }
    if (!inv) throw std::logic_error("non-coprime wheel factors");
    for (U64& v:values) v=U64(U128{v}*inv%m)*other;
    return {m,std::move(values)};
}

struct Checker {
    std::array<std::vector<Mask>,filters.size()> periods;
    std::vector<std::pair<unsigned,std::vector<bool>>> finish_tables;
    U64 through193=0, unresolved=0;

    Checker() {
        for (unsigned i=0; i<filters.size(); ++i) {
            unsigned p=filters[i];
            auto keep=inert(p);
            periods[i].resize(p);
            for (unsigned r=0; r<p; ++r) {
                unsigned a=(unsigned(first%p)+r)%p, step=wheel%p;
                for (unsigned k=0; k<lanes; ++k) {
                    if (keep[a]) periods[i][r][k/64] |= U64{1}<<(k%64);
                    a+=step;
                    if (a>=p) a-=p;
                }
            }
        }
        for (unsigned p=194; p<=691; ++p)
            if (prime(p)) finish_tables.emplace_back(p,inert(p));
    }

    void inspect(U64 r,const Mask& bits) {
        for (unsigned w=0; w<words; ++w) {
            U64 remaining=bits[w];
            while (remaining) {
                unsigned k=64*w+std::countr_zero(remaining);
                remaining &= remaining-1;
                U128 q = first+r+U128{k}*wheel;
                ++through193;
                unsigned witness=0;
                for (const auto& [p,keep] : finish_tables)
                    if (!keep[unsigned(q%p)]) { witness=p; break; }
                if (!witness) ++unresolved;
                std::printf("candidate %s %u\n",decimal(q).c_str(),witness);
            }
        }
    }

    template<unsigned I> void apply(U64 r, Mask& b) {
        const Mask& m=periods[I][r%filters[I]];
        for (unsigned w=0; w<words; ++w) b[w] &= m[w];
        if constexpr (I>=6 && I%2==0) {
            U64 any=0;
            for (auto word:b) any |= word;
            if (!any) return;
        }
        if constexpr (I+1<filters.size()) apply<I+1>(r,b);
        else inspect(r,b);
    }

    void check(U64 r) {
        Mask b = periods[0][r%filters[0]];
        apply<1>(r,b);
    }
};

int main(int argc,char** argv) {
    if (argc!=3) { std::fprintf(stderr,"usage: continuous PARTS INDEX\n"); return 2; }
    unsigned parts=argument(argv[1]), index=argument(argv[2]);
    auto left=make_group(std::array{3,7,13,19,29,37},8,3);
    auto right=make_group(std::array{5,11,17,23,31,41},1,0);
    if (!parts || parts>left.values.size() || index>=parts) return 2;
    if (left.modulus*right.modulus!=wheel ||
        U64(left.values.size())*right.values.size()!=10777536000ULL)
        throw std::logic_error("incorrect wheel");
    Checker checker;
    U64 begin=left.values.size()*index/parts, end=left.values.size()*(index+1)/parts;
    for (U64 i=begin; i<end; ++i)
        for (auto y:right.values) {
            U64 r=left.values[i]+y;
            checker.check(r>=wheel ? r-wheel : r);
        }
    std::printf("part=%u/%u rows=%llu through193=%llu unresolved=%llu\n",index,parts,
        (unsigned long long)((end-begin)*right.values.size()),
        (unsigned long long)checker.through193,(unsigned long long)checker.unresolved);
    return checker.unresolved ? 1 : 0;
}
