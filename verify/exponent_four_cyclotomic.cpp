// Exact subfield classification of the regular 240-gon, including all its divisors.
// Build: c++ -O3 -std=c++17 experiments/exponent_four_cyclotomic.cpp -o /tmp/exponent4
// Run from the repository root: /tmp/exponent4
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>

constexpr int N = 240;
constexpr int DEG = 64;
constexpr int Q = 100801;
constexpr int ROOT = 87881; // order 240 in F_Q
using Vec = std::array<int, DEG>;
using Mask = uint32_t;
using Sparse = std::vector<std::pair<int, int>>;
using Terms = std::array<std::pair<int, int>, 4>;
std::array<Vec, N> powers, inverse_numerators;
std::array<Sparse, N> sparse_powers;
std::vector<int> units, divisors;
std::vector<Mask> subgroups;
int product_index[32][32];
int inverse_orders[N];
int field_products[32][N][N], inverse_products[32][N][N];
std::array<std::array<Vec, N>, N> shifts;

int mod(int n) { return (n % N + N) % N; }
int multiply_mod(int a, int b) { return int(int64_t(a) * b % Q); }
int power_mod(int a, int e) {
    int result = 1;
    while (e) {
        if (e & 1) result = multiply_mod(result, a);
        a = multiply_mod(a, a);
        e >>= 1;
    }
    return result;
}

// x^64 = -x^56 + x^40 + x^32 + x^24 - x^8 - 1 (Phi_240).
Vec shift(Vec a) {
    int top = a.back();
    for (int i = DEG - 1; i > 0; --i) a[i] = a[i - 1];
    a[0] = -top;
    a[8] -= top;
    a[24] += top;
    a[32] += top;
    a[40] += top;
    a[56] -= top;
    return a;
}

Vec product(const Vec& a, const Vec& b) {
    std::array<int64_t, 2 * DEG - 1> polynomial{};
    for (int i = 0; i < DEG; ++i) if (a[i]) {
        for (int j = 0; j < DEG; ++j) if (b[j]) {
            polynomial[i + j] += int64_t(a[i]) * b[j];
        }
    }
    std::array<int64_t, DEG> reduced{};
    for (int i = 0; i < 2 * DEG - 1; ++i) if (polynomial[i]) {
        for (auto [j, coefficient] : sparse_powers[i]) {
            reduced[j] += polynomial[i] * coefficient;
        }
    }
    Vec out{};
    for (int j = 0; j < DEG; ++j) {
        assert(reduced[j] >= INT32_MIN && reduced[j] <= INT32_MAX);
        out[j] = int(reduced[j]);
    }
    return out;
}

void initialize_arithmetic() {
    for (int p = 2; p * p <= Q; ++p) assert(Q % p != 0);
    powers[0][0] = 1;
    for (int k = 1; k < N; ++k) powers[k] = shift(powers[k - 1]);
    assert(shift(powers[N - 1]) == powers[0]);
    for (int k = 0; k < N; ++k) {
        for (int i = 0; i < DEG; ++i) if (powers[k][i]) {
            sparse_powers[k].emplace_back(i, powers[k][i]);
        }
    }
    for (int k = 1; k < N; ++k) {
        int order = N / std::gcd(N, k);
        inverse_orders[k] = order;
        // (z^k-1)^{-1} = (sum j z^{kj})/order.
        for (int j = 0; j < order; ++j) {
            for (auto [i, coefficient] : sparse_powers[(j * k) % N]) {
                inverse_numerators[k][i] += j * coefficient;
            }
        }
        Vec check = product(inverse_numerators[k], powers[k]);
        for (int i = 0; i < DEG; ++i) {
            assert(check[i] - inverse_numerators[k][i] == (i == 0 ? order : 0));
        }
    }
    assert(power_mod(ROOT, N) == 1);
    for (int p : {2, 3, 5}) assert(power_mod(ROOT, N / p) != 1);
    assert((power_mod(ROOT, 64) + power_mod(ROOT, 56) - power_mod(ROOT, 40)
            - power_mod(ROOT, 32) - power_mod(ROOT, 24) + power_mod(ROOT, 8) + 1) % Q == 0);
    for (int u = 0; u < 32; ++u) {
        int factors[N]{}, inverses[N]{};
        for (int i = 1; i < N; ++i) {
            factors[i] = power_mod(ROOT, (units[u] * i) % N) - 1;
            assert(factors[i] > 0);
            inverses[i] = power_mod(factors[i], Q - 2);
            assert(multiply_mod(factors[i], inverses[i]) == 1);
        }
        for (int i = 1; i < N; ++i) for (int j = 1; j < N; ++j) {
            field_products[u][i][j] = multiply_mod(factors[i], factors[j]);
            inverse_products[u][i][j] = multiply_mod(inverses[i], inverses[j]);
        }
    }
}

Mask adjoin(Mask h, int generator) {
    Mask result = h;
    int current = generator;
    while (!(h & (Mask(1) << current))) {
        for (int i = 0; i < 32; ++i) if (h & (Mask(1) << i)) {
            result |= Mask(1) << product_index[i][current];
        }
        current = product_index[current][generator];
    }
    return result;
}

void initialize_group() {
    for (int i = 1; i < N / 2; ++i) if (std::gcd(i, N) == 1) units.push_back(i);
    assert(units.size() == 32 && units[0] == 1);
    for (int i = 0; i < 32; ++i) for (int j = 0; j < 32; ++j) {
        int u = units[i] * units[j] % N;
        u = std::min(u, N - u);
        product_index[i][j] = int(std::lower_bound(units.begin(), units.end(), u) - units.begin());
    }
    subgroups.push_back(1);
    std::set<Mask> found{1};
    for (size_t i = 0; i < subgroups.size(); ++i) {
        Mask h = subgroups[i];
        for (int j = 1; j < 32; ++j) if (!(h & (Mask(1) << j))) {
            Mask larger = adjoin(h, j);
            if (found.insert(larger).second) subgroups.push_back(larger);
        }
    }
    std::sort(subgroups.begin(), subgroups.end(), [](Mask a, Mask b) {
        int size_a = __builtin_popcount(a), size_b = __builtin_popcount(b);
        return size_a == size_b ? a < b : size_a > size_b;
    });
    for (int d = 1; d <= N; ++d) if (N % d == 0) divisors.push_back(d);
}

Terms terms(int i, int j) {
    return {{{i + j, 1}, {i, -1}, {j, -1}, {0, 1}}};
}

// Test N(z^u)D(z)-N(z)D(z^u)=0 in Z[x]/Phi_240 exactly.
bool fixed(int u, int b, int c, int d, int gap) {
    Vec difference{};
    for (auto [i, a] : terms(c, d)) for (auto [j, h] : terms(b, gap)) {
        for (auto [k, e] : sparse_powers[(u * i + j) % N]) difference[k] += a * h * e;
        for (auto [k, e] : sparse_powers[(i + u * j) % N]) difference[k] -= a * h * e;
    }
    return std::all_of(difference.begin(), difference.end(), [](int x) { return x == 0; });
}

int evaluate(int u, int b, int c, int d, int gap) {
    return multiply_mod(field_products[u][c][d], inverse_products[u][b][gap]);
}

Mask joint_stabilizer(int b, int c, int d, int gap) {
    int b2 = d - c, c2 = N - c, d2 = mod(b - c), gap2 = N - gap;
    int t = evaluate(0, b, c, d, gap);
    int s = evaluate(0, b2, c2, d2, gap2);
    Mask result = 1;
    for (int u = 1; u < 32; ++u) {
        if (evaluate(u, b, c, d, gap) != t || evaluate(u, b2, c2, d2, gap2) != s) continue;
        if (fixed(units[u], b, c, d, gap) && fixed(units[u], b2, c2, d2, gap2)) {
            result |= Mask(1) << u;
        }
    }
    return result;
}

struct PointKey {
    Vec numerator;
    int denominator;
    bool operator==(const PointKey& other) const {
        return denominator == other.denominator && numerator == other.numerator;
    }
};
struct PointHash {
    size_t operator()(const PointKey& key) const {
        uint64_t h = key.denominator;
        for (int v : key.numerator) h = (h ^ uint32_t(v)) * 1099511628211ULL;
        return size_t(h ^ (h >> 32));
    }
};

void prepare_shifts(int b) {
    for (int gap = 1; gap < N; ++gap) {
        shifts[gap][0] = product(inverse_numerators[b], inverse_numerators[gap]);
        for (int i = 1; i < N; ++i) shifts[gap][i] = shift(shifts[gap][i - 1]);
    }
}
PointKey point_key(int b, int c, int d, int gap) {
    const auto& s = shifts[gap];
    PointKey result{{}, inverse_orders[b] * inverse_orders[gap]};
    int gcd = result.denominator;
    for (int i = 0; i < DEG; ++i) {
        result.numerator[i] = s[(c + d) % N][i] - s[c][i] - s[d][i] + s[0][i];
        gcd = std::gcd(gcd, result.numerator[i]);
    }
    result.denominator /= gcd;
    for (int& v : result.numerator) v /= gcd;
    return result;
}

struct PairInfo { Mask fixed_group; int support; };
struct PointInfo { int inside = -1; std::vector<PairInfo> pairs; };

int conductor(Mask h) {
    for (int f : divisors) {
        bool contains_kernel = true;
        for (int i = 0; i < 32; ++i) {
            if ((units[i] % f == 1 % f || (units[i] + 1) % f == 0) && !(h & (Mask(1) << i))) {
                contains_kernel = false;
                break;
            }
        }
        if (contains_kernel) return f;
    }
    assert(false);
    return 0;
}
int quotient_exponent(Mask h) {
    int exponent = 1;
    for (int i = 1; i < 32; ++i) {
        int current = i, e = 1;
        while (!(h & (Mask(1) << current))) {
            current = product_index[current][i];
            ++e;
        }
        exponent = std::lcm(exponent, e);
    }
    return exponent;
}

int main() {
    initialize_group();
    initialize_arithmetic();
    int ns = int(subgroups.size()), nd = int(divisors.size());
    std::unordered_map<Mask, std::vector<int>> contained;
    std::unordered_map<Mask, int> ids;
    for (int j = 0; j < ns; ++j) {
        ids[subgroups[j]] = j;
        for (int i = 0; i < ns; ++i) {
            if ((subgroups[j] & subgroups[i]) == subgroups[i]) contained[subgroups[j]].push_back(i);
        }
    }
    std::vector<std::vector<int>> eligible_divisors(N + 1);
    for (int d : divisors) for (int m = 0; m < nd; ++m) {
        if (divisors[m] % d == 0) eligible_divisors[d].push_back(m);
    }
    using Hist = std::array<std::array<int64_t, 121>, 2>;
    std::vector<Hist> anchored(ns * nd);
    std::vector<int> counts(ns * nd), touched;
    std::vector<bool> twisted_quartic(ns);
    for (int i = 0; i < ns; ++i) {
        int f = conductor(subgroups[i]);
        twisted_quartic[i] = __builtin_popcount(subgroups[i]) == 8
                          && quotient_exponent(subgroups[i]) == 4 && (f == 40 || f == 48);
    }
    std::map<std::pair<Mask, int>, int64_t> pair_counts;
    std::map<std::pair<Mask, int>, int64_t> trapezoid_counts;
    std::map<int, std::set<std::array<int, 4>>> twisted_quartic_trapezoids;
    for (int b = 1; b <= N / 2; ++b) {
        prepare_shifts(b);
        int weight = b == N / 2 ? 1 : 2;
        std::unordered_map<PointKey, PointInfo, PointHash> points;
        for (int c = 1; c < N; ++c) if (c != b) {
            for (int d = c + 1; d < N; ++d) if (d != b) {
                int gap = mod(c + d - b);
                if (!gap) continue;
                Mask fixed_group = joint_stabilizer(b, c, d, gap);
                assert(contained.count(fixed_group));
                int support = N / std::gcd(N, std::gcd(b, std::gcd(c, d)));
                bool center = b == N / 2 && d - c == N / 2;
                if (!center) {
                    pair_counts[{fixed_group, support}] += weight;
                    bool trapezoid = mod(b + d - c) == 0 || mod(b + c - d) == 0;
                    if (trapezoid) trapezoid_counts[{fixed_group, support}] += weight;
                    int field = ids.at(fixed_group);
                    if (twisted_quartic[field]) {
                        assert(trapezoid);
                        assert(support == conductor(subgroups[field]));
                        std::array<int, 4> vertices{0, b, c, d};
                        std::array<int, 4> canonical{N, N, N, N};
                        for (int a : vertices) {
                            std::array<int, 4> rotated{};
                            for (int i = 0; i < 4; ++i) rotated[i] = mod(vertices[i] - a) / (N / support);
                            std::sort(rotated.begin(), rotated.end());
                            canonical = std::min(canonical, rotated);
                        }
                        twisted_quartic_trapezoids[field].insert(canonical);
                    }
                }
                int inside = (c < b) != (d < b);
                auto& point = points[point_key(b, c, d, gap)];
                assert(point.inside == -1 || point.inside == inside);
                point.inside = inside;
                point.pairs.push_back({fixed_group, support});
            }
        }
        for (const auto& [key, point] : points) {
            for (const auto& pair : point.pairs) {
                for (int i : contained.at(pair.fixed_group)) {
                    for (int m : eligible_divisors[pair.support]) {
                        int index = i * nd + m;
                        if (counts[index]++ == 0) touched.push_back(index);
                    }
                }
            }
            for (int index : touched) {
                assert(counts[index] < 120);
                anchored[index][point.inside][counts[index] + 1] += weight;
                counts[index] = 0;
            }
            touched.clear();
        }
        if (b % 10 == 0) std::cerr << "anchor " << b << '/' << N / 2 << '\n';
    }
    std::ofstream fields("data/exponent-four-subfields.csv");
    fields << "id,degree,conductor,exponent,galois_subgroup,effective_id\n";
    std::set<Mask> effective_groups;
    for (int i = 0; i < ns; ++i) {
        Mask h = subgroups[i], effective = ~Mask(0);
        for (const auto& [key, number] : pair_counts) {
            Mask fixed_group = key.first;
            if ((h & fixed_group) == h) effective &= fixed_group;
        }
        assert((h & effective) == h);
        effective_groups.insert(effective);
        fields << i << ',' << 32 / __builtin_popcount(h) << ',' << conductor(h) << ','
               << quotient_exponent(h) << ',';
        bool first = true;
        for (int j = 0; j < 32; ++j) if (h & (Mask(1) << j)) {
            if (!first) fields << ';';
            fields << units[j];
            first = false;
        }
        fields << ',' << ids.at(effective) << '\n';
    }
    std::ofstream distributions("data/exponent-four-intersection-counts.csv");
    distributions << "field_id,polygon,inside,multiplicity,points\n";
    for (int i = 0; i < ns; ++i) for (int m = 0; m < nd; ++m) {
        int n = divisors[m];
        for (int inside = 0; inside <= 1; ++inside) for (int k = 2; k <= 120; ++k) {
            int64_t numerator = anchored[i * nd + m][inside][k] * n;
            assert(numerator % (2 * k) == 0);
            if (numerator) distributions << i << ',' << n << ',' << inside << ',' << k << ',' << numerator / (2 * k) << '\n';
        }
    }
    std::ofstream pairs("data/exponent-four-minimal-pair-fields.csv");
    pairs << "field_id,endpoint_order,unordered_pairs_in_regular_240_gon,trapezoid_pairs\n";
    for (const auto& [key, number] : pair_counts) {
        assert(number * N % 4 == 0);
        int64_t trapezoids = trapezoid_counts[key];
        assert(trapezoids * N % 4 == 0);
        pairs << ids.at(key.first) << ',' << key.second << ',' << number * N / 4 << ',' << trapezoids * N / 4 << '\n';
    }
    std::ofstream twisted("data/exponent-four-twisted-quartic-trapezoids.csv");
    twisted << "field_id,endpoint_order,a,b,c,d\n";
    for (const auto& [field, shapes] : twisted_quartic_trapezoids) {
        for (auto vertices : shapes) {
            twisted << field << ',' << conductor(subgroups[field]);
            for (int v : vertices) twisted << ',' << v;
            twisted << '\n';
        }
    }
    std::cerr << ns << " subfields, " << effective_groups.size() << " effective fields\n";
}
