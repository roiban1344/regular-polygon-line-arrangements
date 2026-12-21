// Exact mixed-parity four-vertex configurations over the twisted cyclotomic fields.
// Build: c++ -O3 -std=c++17 experiments/twisted_cyclotomic_trapezoids.cpp -o /tmp/twisted2
// Run: /tmp/twisted2 3 8 3 (first m, last m, odd conductor q).
// Counts rotation classes, excluding rectangles (whose diagonals meet at the centre).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

constexpr int Q = 161281; // Q-1 = 512 * 315
constexpr int GENERATOR = 23;
using Quad = std::array<int, 4>;
using Terms = std::array<std::pair<int, int>, 4>;

int multiply(int a, int b) { return int(int64_t(a) * b % Q); }
int power(int a, int exponent) {
    int result = 1;
    for (; exponent; exponent >>= 1, a = multiply(a, a)) {
        if (exponent & 1) result = multiply(result, a);
    }
    return result;
}
int mod(int x, int n) { return (x % n + n) % n; }

std::vector<int> cyclotomic(int n) {
    std::vector<std::vector<int>> polynomials(n+1);
    for (int d = 1; d <= n; ++d) if (n%d == 0) {
        // Divide x^d - 1 by the cyclotomic polynomials of proper divisors.
        std::vector<int> p(d+1);
        p[0] = -1;
        p[d] = 1;
        for (int e = 1; e < d; ++e) if (d%e == 0) {
            const auto& factor = polynomials[e];
            int degree = int(factor.size())-1;
            std::vector<int> quotient(p.size()-degree);
            for (int i = int(p.size())-1; i >= degree; --i) {
                int coefficient = p[i];
                quotient[i-degree] = coefficient;
                for (int j = 0; j <= degree; ++j) p[i-degree+j] -= coefficient*factor[j];
            }
            assert(std::all_of(p.begin(),p.end(),[](int x) { return x == 0; }));
            p = std::move(quotient);
        }
        polynomials[d] = std::move(p);
    }
    return polynomials[n];
}

Quad canonical(Quad quad, int n) {
    Quad result{n, n, n, n};
    for (int a : quad) {
        Quad rotated;
        for (int i = 0; i < 4; ++i) rotated[i] = mod(quad[i] - a, n);
        std::sort(rotated.begin(), rotated.end());
        result = std::min(result, rotated);
    }
    return result;
}
Terms terms(int a, int b) { return {{{a+b, 1}, {a, -1}, {b, -1}, {0, 1}}}; }

class Arithmetic {
    int n, degree, automorphism;
    std::vector<int> f, inverse, hf, hinverse;
    std::vector<std::vector<std::pair<int, int>>> monomials;
public:
    Arithmetic(int m, int q) : n(q << m), degree(0), automorphism(0),
            f(n), inverse(n), hf(n), hinverse(n), monomials(n) {
        assert((Q-1) % n == 0);
        int two_power = 1 << m;
        for (int u = 1; u < n; ++u) {
            if (u % two_power == 1 + two_power/2 && u % q == q-1) automorphism = u;
        }
        assert(automorphism != 0);
        int root = power(GENERATOR, (Q-1)/n);
        assert(power(root,n) == 1);
        for (int d = 1; d < n; ++d) if (n%d == 0) assert(power(root,d) != 1);
        for (int k = 1; k < n; ++k) {
            f[k] = power(root,k)-1;
            inverse[k] = power(f[k],Q-2);
            assert(multiply(f[k],inverse[k]) == 1);
        }
        for (int k = 1; k < n; ++k) {
            hf[k] = f[k*automorphism % n];
            hinverse[k] = inverse[k*automorphism % n];
        }
        // Phi_{q*2^m}(x) = Phi_{2q}(x^(2^(m-1))).
        int half = two_power/2;
        auto polynomial = cyclotomic(2*q);
        int block_degree = int(polynomial.size())-1;
        degree = half*block_degree;
        int evaluation = 0;
        for (int j = 0; j <= block_degree; ++j) {
            evaluation = (evaluation+polynomial[j]*power(root,half*j)) % Q;
        }
        assert(evaluation == 0);
        // Reduce the powers of y = x^(2^(m-1)) first, then restore the residue modulo half.
        std::vector<std::vector<int>> block_powers(2*q,std::vector<int>(block_degree));
        block_powers[0][0] = 1;
        for (int k = 1; k < 2*q; ++k) {
            auto& previous = block_powers[k-1];
            int top = previous.back();
            for (int j = 0; j < block_degree; ++j) {
                block_powers[k][j] = (j == 0 ? 0 : previous[j-1])-top*polynomial[j];
            }
        }
        for (int k = 0; k < n; ++k) {
            int offset = k % half;
            for (int j = 0; j < block_degree; ++j) {
                int coefficient = block_powers[k/half][j];
                if (coefficient) monomials[k].emplace_back(offset+j*half,coefficient);
            }
        }
    }
    bool modular_fixed(int b, int c, int d, int gap) const {
        int t = multiply(multiply(f[c],f[d]),multiply(inverse[b],inverse[gap]));
        int ht = multiply(multiply(hf[c],hf[d]),multiply(hinverse[b],hinverse[gap]));
        return t == ht;
    }
    bool fixed(int b, int c, int d, int gap) const {
        std::vector<int> coefficients(degree);
        for (auto [i,v] : terms(c,d)) for (auto [j,w] : terms(b,gap)) {
            for (auto [k,z] : monomials[(i*automorphism+j)%n]) coefficients[k] += v*w*z;
            for (auto [k,z] : monomials[(i+j*automorphism)%n]) coefficients[k] -= v*w*z;
        }
        return std::all_of(coefficients.begin(),coefficients.end(),[](int x) { return x == 0; });
    }
    bool eligible(int a, int b, int c) const {
        // Crossing diagonals (0,b),(a,c). Rotate the second diagonal back to 0 as well.
        int gap = a+c-b;
        assert(gap > 0 && gap < n);
        int b2 = c-a, c2 = n-a, d2 = b-a, gap2 = n-gap;
        return modular_fixed(b,a,c,gap) && modular_fixed(b2,c2,d2,gap2)
            && fixed(b,a,c,gap) && fixed(b2,c2,d2,gap2);
    }
};

int main(int argc, char** argv) {
    int lo = argc >= 2 ? std::atoi(argv[1]) : 3;
    int hi = argc >= 3 ? std::atoi(argv[2]) : 8;
    int q = argc >= 4 ? std::atoi(argv[3]) : 3;
    assert(3 <= lo && lo <= hi && hi <= 9 && q >= 3 && 315%q == 0);
    for (int d = 2; d*d <= Q; ++d) assert(Q%d != 0);
    int phi = 0;
    for (int k = 1; k < q; ++k) if (std::gcd(k,q) == 1) ++phi;
    std::cout << "m,odd_conductor,polygon,field_degree,mixed_rotation_classes,primitive_rotation_classes,constructed_classes,extra_classes\n";
    for (int m = lo; m <= hi; ++m) {
        int n = q << m;
        Arithmetic arithmetic(m,q);
        std::set<Quad> expected, found;
        for (int j = 1; j < (1 << (m-1)); j += 2) {
            for (int k = 1; k <= (q-1)/2; ++k) {
                int b = (1 << m)*k;
                expected.insert(canonical({q*j,n-q*j,b,n-b},n));
            }
        }
        assert(expected.size() == size_t((1 << (m-3))*(q-1)));
        // A rotation class is described by the lexicographically minimal circular gap sequence.
        // Its first gap is no greater than any of the other three.
        for (int a = 1; a <= n/4; ++a) {
            for (int b = 2*a; b <= n-2*a; ++b) {
                for (int c = b+a; c <= n-a; ++c) {
                    if (b == n/2 && c-a == n/2) continue;
                    if (((a|b|c)&1) == 0) continue;
                    Quad quad{0,a,b,c};
                    if (a == b-a || a == c-b || a == n-c) {
                        if (quad != canonical(quad,n)) continue;
                    }
                    if (arithmetic.eligible(a,b,c)) found.insert(quad);
                }
            }
        }
        for (const Quad& shape : expected) assert(found.count(shape));
        size_t extras = found.size()-expected.size();
        size_t primitive = 0;
        for (const auto& quad : found) {
            if (std::gcd(n,std::gcd(quad[1],std::gcd(quad[2],quad[3]))) == 1) ++primitive;
        }
        std::cout << m << ',' << q << ',' << n << ',' << ((1 << (m-3))*phi) << ',' << found.size()
                  << ',' << primitive << ',' << expected.size() << ',' << extras << std::endl;
        for (const auto& quad : found) if (!expected.count(quad)) {
            std::cerr << "extra m=" << m;
            for (int v : quad) std::cerr << ' ' << v;
            std::cerr << '\n';
        }
    }
}
