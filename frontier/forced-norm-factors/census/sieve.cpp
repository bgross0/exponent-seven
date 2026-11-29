// Search one residue interval in each of the 128 wheel periods immediately after
// EKN Algorithm 5. Output non-inert witnesses implicitly by exhausting every lane.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = unsigned __int128;
constexpr Word wheel = 2459559130353965640ULL;
constexpr Wide first = Wide{128} * wheel;
constexpr unsigned last_prime = 691;
constexpr std::array left_primes{3, 5, 7, 17, 19, 29, 37, 43};
constexpr std::array right_primes{11, 13, 23, 31, 41, 47};
constexpr std::array filter_primes{53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
    103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
    181, 191, 193};

std::string decimal(Wide n) {
    if (n < 10) return std::string(1, char('0' + n));
    return decimal(n / 10) + char('0' + n % 10);
}

Word argument(const char* value) {
    std::string s(value);
    Word n;
    auto [end, err] = std::from_chars(s.data(), s.data() + s.size(), n);
    if (err != std::errc{} || end != s.data() + s.size())
        throw std::invalid_argument("expected an unsigned decimal integer");
    return n;
}

bool prime(unsigned p) {
    if (p < 2) return false;
    for (unsigned d = 2; d*d <= p; ++d) if (p % d == 0) return false;
    return true;
}

// Index by the absolute conductor q mod p. Zero also rules out a prime q > p.
std::vector<bool> inert_table(unsigned p) {
    std::vector<bool> keep(p, true);
    for (unsigned x = 0; x < p; ++x) keep[(p - x*x % p) % p] = false;
    return keep;
}

struct Group {
    Word modulus;
    std::vector<Word> residues;
};

template<std::size_t N>
Group lift(const std::array<int,N>& primes, Word modulus, Word initial) {
    std::vector<Word> residues{initial};
    for (unsigned p : primes) {
        auto allowed = inert_table(p);
        std::vector<Word> next;
        next.reserve(residues.size() * ((p-1)/2));
        for (Word r : residues)
            for (Word j = 0; j < p; ++j) {
                Word v = r + modulus*j;
                if (allowed[v % p]) next.push_back(v);
            }
        residues = std::move(next);
        modulus *= p;
    }
    return {modulus, std::move(residues)};
}

// These two projections add modulo the wheel to the unique CRT representative.
void project(Group& group, Word other) {
    // Inverse by the extended Euclidean algorithm. The group moduli fit in 64 bits.
    std::int64_t a = other % group.modulus, b = group.modulus, x = 1, y = 0;
    while (b) {
        auto q = a / b;
        auto r = a % b, z = x-q*y;
        a = b; b = r; x = y; y = z;
    }
    if (a != 1) throw std::logic_error("non-coprime wheel groups");
    Word inv = x < 0 ? Word(std::int64_t(group.modulus) + x) : Word(x);
    for (Word& r : group.residues) r = Word(Wide{r}*inv % group.modulus) * other;
    std::sort(group.residues.begin(), group.residues.end());
}

struct Bits { Word low, high; };

struct Search {
    std::array<std::vector<Bits>, filter_primes.size()> masks;
    std::vector<std::pair<unsigned, std::vector<bool>>> remaining;
    std::array<Word,128> after193{};
    Word bases = 0, unresolved = 0;

    Search() {
        for (std::size_t i = 0; i < filter_primes.size(); ++i) {
            unsigned p = filter_primes[i];
            auto keep = inert_table(p);
            for (unsigned r = 0; r < p; ++r) {
                Bits bits{};
                unsigned residue = (unsigned(first % p) + r) % p;
                for (unsigned k = 0; k < 128; ++k) {
                    if (keep[residue]) (k < 64 ? bits.low : bits.high) |= Word{1} << (k % 64);
                    residue = (residue + wheel % p) % p;
                }
                masks[i].push_back(bits);
            }
        }
        for (unsigned p = 194; p <= last_prime; ++p)
            if (prime(p)) remaining.emplace_back(p, inert_table(p));
    }

    void finish(Word r, Word bits, unsigned base_lane) {
        while (bits) {
            unsigned k = base_lane + std::countr_zero(bits);
            bits &= bits-1;
            Wide q = first + r + Wide{k} * wheel;
            ++after193[k];
            bool survives = true;
            for (const auto& [p, keep] : remaining)
                if (!keep[std::size_t(q % p)]) { survives = false; break; }
            if (survives) {
                ++unresolved;
                std::cout << "unresolved " << decimal(q) << '\n';
            }
        }
    }

    // Fixed primes allow division by constants in the inner loop.
    template<std::size_t I = 0> void filter(Word r, Bits b) {
        const Bits m = masks[I][r % filter_primes[I]];
        b.low &= m.low; b.high &= m.high;
        if (!(b.low | b.high)) return;
        if constexpr (I+1 < filter_primes.size()) filter<I+1>(r,b);
        else { finish(r,b.low,0); finish(r,b.high,64); }
    }

    // x+y is either the canonical representative or that representative plus W.
    void scan(const Group& left, const Group& right, Word low, Word high) {
        for (Word carry : {Word{0}, wheel}) {
            std::size_t begin = 0, end = 0;
            for (auto it = left.residues.rbegin(); it != left.residues.rend(); ++it) {
                Word x = *it;
                while (begin < right.residues.size() && x+right.residues[begin] < low+carry) ++begin;
                if (end < begin) end = begin;
                while (end < right.residues.size() && x+right.residues[end] < high+carry) ++end;
                bases += end-begin;
                for (auto j = begin; j < end; ++j)
                    filter(x+right.residues[j]-carry, {~Word{0}, ~Word{0}});
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) { std::cerr << "usage: sieve NUMBER_OF_SHARDS ZERO_BASED_SHARD\n"; return 2; }
    Word shards = argument(argv[1]), index = argument(argv[2]);
    if (!shards || shards > wheel || index >= shards) return 2;
    Word low = Wide{wheel} * index / shards, high = Wide{wheel} * (index+1) / shards;
    Group left = lift(left_primes, 8, 3), right = lift(right_primes, 1, 0);
    if (left.modulus * right.modulus != wheel ||
        Wide{left.residues.size()} * right.residues.size() != 5205549888000ULL)
        throw std::logic_error("wheel enumeration disagrees with product formula");
    project(left,right.modulus); project(right,left.modulus);
    Search search;
    search.scan(left,right,low,high);
    std::cout << "wheel=" << wheel << " shard=" << index << '/' << shards
              << " offsets=[" << low << ',' << high << ") lanes=128\n"
              << "first_interval=[" << decimal(first+low) << ',' << decimal(first+high)
              << ") bases=" << search.bases << " lane_candidates=" << decimal(Wide{128}*search.bases)
              << "\nafter193";
    for (auto count : search.after193) std::cout << ' ' << count;
    std::cout << "\nunresolved=" << search.unresolved << '\n';
    return search.unresolved ? 1 : 0;
}
