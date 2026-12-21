// Exact four-vertex field membership, independent of the tensor classification.
// c++ -O3 -std=c++17 -Wall -Wextra experiments/cyclotomic_four_point_fields.cpp -o /tmp/four-fields
// /tmp/four-fields compose 280 8 5 7
// /tmp/four-fields proper 84 90 126 180 210 360
// /tmp/four-fields rational-radius 6 12 30 60
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using Quad = std::array<int,4>;
using Terms = std::array<std::pair<int,int>,4>;
using Sparse = std::vector<std::pair<int,int>>;

bool prime(int p) {
    if (p < 2) return false;
    for (int d = 2; int64_t(d)*d <= p; ++d) if (p%d == 0) return false;
    return true;
}
int mod(int a, int n) { return (a%n+n)%n; }
int multiply(int a, int b, int p) { return int(int64_t(a)*b%p); }
int power(int a, int e, int p) {
    int result = 1;
    for (; e; e >>= 1, a = multiply(a,a,p)) if (e&1) result = multiply(result,a,p);
    return result;
}
std::vector<int> cyclotomic(int n) {
    std::vector<std::vector<int>> polynomials(n+1);
    for (int d = 1; d <= n; ++d) if (n%d == 0) {
        std::vector<int> coefficients(d+1);
        coefficients[0] = -1;
        coefficients[d] = 1;
        for (int e = 1; e < d; ++e) if (d%e == 0) {
            const auto& factor = polynomials[e];
            int degree = int(factor.size())-1;
            std::vector<int> quotient(coefficients.size()-degree);
            for (int i = int(coefficients.size())-1; i >= degree; --i) {
                int coefficient = coefficients[i];
                quotient[i-degree] = coefficient;
                for (int j = 0; j <= degree; ++j) coefficients[i-degree+j] -= coefficient*factor[j];
            }
            assert(std::all_of(coefficients.begin(),coefficients.end(),[](int x) { return x == 0; }));
            coefficients = std::move(quotient);
        }
        polynomials[d] = std::move(coefficients);
    }
    return polynomials[n];
}
Terms terms(int a, int b) { return {{{a+b,1},{a,-1},{b,-1},{0,1}}}; }
Quad canonical(Quad quad, int n) {
    Quad result{n,n,n,n};
    for (int a : quad) {
        Quad rotated;
        for (int i = 0; i < 4; ++i) rotated[i] = mod(quad[i]-a,n);
        std::sort(rotated.begin(),rotated.end());
        result = std::min(result,rotated);
    }
    return result;
}

class Arithmetic {
    int n, degree, p;
    std::vector<int> factors, inverses, roots;
    std::vector<Sparse> monomials;
public:
    explicit Arithmetic(int n) : n(n), degree(0), p(0), factors(n), inverses(n), roots(n), monomials(n) {
        for (int k = 100000/n+1; ; ++k) if (prime(k*n+1)) { p = k*n+1; break; }
        std::vector<int> prime_divisors;
        for (int d = 2; d <= n; ++d) if (n%d == 0 && prime(d)) prime_divisors.push_back(d);
        int root = 0;
        for (int g = 2; g < p && root == 0; ++g) {
            int candidate = power(g,(p-1)/n,p);
            if (std::all_of(prime_divisors.begin(),prime_divisors.end(),[&](int d) {
                return power(candidate,n/d,p) != 1;
            })) root = candidate;
        }
        assert(root && power(root,n,p) == 1);
        auto polynomial = cyclotomic(n);
        degree = int(polynomial.size())-1;
        int evaluation = 0;
        for (int k = degree; k >= 0; --k) evaluation = mod(multiply(evaluation,root,p)+polynomial[k],p);
        assert(evaluation == 0);
        std::vector<int> vector(degree);
        vector[0] = 1;
        for (int k = 0; k < n; ++k) {
            for (int j = 0; j < degree; ++j) if (vector[j]) monomials[k].emplace_back(j,vector[j]);
            int top = vector.back();
            for (int j = degree-1; j >= 0; --j) vector[j] = (j ? vector[j-1] : 0)-top*polynomial[j];
        }
        assert(vector[0] == 1 && std::count(vector.begin()+1,vector.end(),0) == degree-1);
        roots[0] = 1;
        for (int k = 1; k < n; ++k) {
            roots[k] = power(root,k,p);
            factors[k] = roots[k]-1;
            inverses[k] = power(factors[k],p-2,p);
            assert(multiply(factors[k],inverses[k],p) == 1);
        }
    }
    int parameter(int u, int b, int c, int d, int gap) const {
        return multiply(multiply(factors[c*u%n],factors[d*u%n],p),
                        multiply(inverses[b*u%n],inverses[gap*u%n],p),p);
    }
    bool fixed_exact(int u, int b, int c, int d, int gap) const {
        std::vector<int> coefficients(degree);
        for (auto [i,v] : terms(c,d)) for (auto [j,w] : terms(b,gap)) {
            for (auto [k,z] : monomials[(i*u+j)%n]) coefficients[k] += v*w*z;
            for (auto [k,z] : monomials[(i+j*u)%n]) coefficients[k] -= v*w*z;
        }
        return std::all_of(coefficients.begin(),coefficients.end(),[](int x) { return x == 0; });
    }
    bool fixed(int u, const Quad& quad, int t, int s) const {
        // Crossing diagonals (0,b),(a,c). The second is rotated to start at 0.
        int a = quad[1], b = quad[2], c = quad[3], gap = a+c-b;
        int b2 = c-a, c2 = n-a, d2 = b-a, gap2 = n-gap;
        return parameter(u,b,a,c,gap) == t && parameter(u,b2,c2,d2,gap2) == s
            && fixed_exact(u,b,a,c,gap) && fixed_exact(u,b2,c2,d2,gap2);
    }
    std::pair<int,int> parameters(const Quad& quad) const {
        int a = quad[1], b = quad[2], c = quad[3], gap = a+c-b;
        return {parameter(1,b,a,c,gap),parameter(1,c-a,n-a,b-a,n-gap)};
    }
    int radius_modular(int b, int c, int d, int u) const {
        int sum = mod(1+roots[b*u%n]-roots[c*u%n]-roots[d*u%n],p);
        int conjugate = mod(1+roots[mod(-b*u,n)]-roots[mod(-c*u,n)]-roots[mod(-d*u,n)],p);
        int gap = mod((c+d-b)*u,n);
        assert(gap != 0);
        return multiply(multiply(sum,conjugate,p),multiply(inverses[gap],inverses[n-gap],p),p);
    }
    std::pair<int,int> rational_radius(int b, int c, int d, int test_unit) const {
        if (radius_modular(b,c,d,1) != radius_modular(b,c,d,test_unit)) return {0,0};
        const Terms terms = {{{0,1},{b,1},{c,-1},{d,-1}}};
        std::vector<int> numerator(degree), denominator(degree);
        for (auto [i,v] : terms) for (auto [j,w] : terms) {
            for (auto [k,z] : monomials[mod(i-j,n)]) numerator[k] += v*w*z;
        }
        denominator[0] = 2;
        int gap = mod(c+d-b,n);
        for (int exponent : {gap,n-gap}) {
            for (auto [k,z] : monomials[exponent]) denominator[k] -= z;
        }
        int k = int(std::find_if(denominator.begin(),denominator.end(),[](int x){return x != 0;})-denominator.begin());
        assert(k < degree);
        int num = numerator[k], den = denominator[k];
        if (num == 0) return {0,0};
        for (int j = 0; j < degree; ++j) if (numerator[j]*den != denominator[j]*num) return {0,0};
        int g = std::gcd(num,den);
        if (den < 0) g = -g;
        assert(num/g > 0 && den/g > 0);
        return {num/g,den/g};
    }
};

bool rectangle(const Quad& x, int n) { return 2*x[2] == n && 2*(x[3]-x[1]) == n; }
bool trapezoid(const Quad& x, int n) {
    // The crossing diagonal pair cannot be parallel; the other two pairs can.
    return mod(x[1]-x[2]-x[3],n) == 0 || mod(x[3]-x[1]-x[2],n) == 0;
}

template<class Function> void each_quad(int n, Function process) {
    // First circular gap is the smallest; check ties by choosing the minimal rotation.
    for (int a = 1; a <= n/4; ++a) for (int b = 2*a; b <= n-2*a; ++b) {
        for (int c = b+a; c <= n-a; ++c) {
            Quad x{0,a,b,c};
            if (rectangle(x,n)) continue;
            if ((a == b-a || a == c-b || a == n-c) && x != canonical(x,n)) continue;
            process(x);
        }
    }
}

std::vector<int> prime_order_subgroups(int n) {
    std::set<int> seen;
    std::vector<int> result;
    for (int u = 2; 2*u < n; ++u) if (std::gcd(u,n)==1 && !seen.count(u)) {
        int current = u, order = 1;
        while (current != 1 && current != n-1) { current = current*u%n; ++order; }
        if (!prime(order)) continue;
        result.push_back(u);
        for (int j = 0, v = 1; j < order; ++j, v = v*u%n) seen.insert(std::min(v,n-v));
    }
    return result;
}
void proper(int n) {
    Arithmetic arithmetic(n);
    auto automorphisms = prime_order_subgroups(n);
    int64_t tested = 0, proper_count = 0;
    each_quad(n,[&](const Quad& x) {
        if (trapezoid(x,n) || std::gcd(n,std::gcd(x[1],std::gcd(x[2],x[3]))) != 1) return;
        ++tested;
        auto [t,s] = arithmetic.parameters(x);
        for (int u : automorphisms) if (arithmetic.fixed(u,x,t,s)) {
            if (proper_count < 10) {
                std::cerr << "nontrapezoid n=" << n << " u=" << u;
                for (int a : x) std::cerr << ' ' << a;
                std::cerr << '\n';
            }
            ++proper_count;
            break;
        }
    });
    std::cout << n << ',' << automorphisms.size() << ',' << tested << ',' << proper_count << std::endl;
}

void rational_radius(int n) {
    Arithmetic arithmetic(n);
    int test_unit = 1;
    for (int u = 2; 2*u < n; ++u) if (std::gcd(u,n)==1) {test_unit=u;break;}
    each_quad(n,[&](const Quad& quad) {
        if (std::gcd(n,std::gcd(quad[1],std::gcd(quad[2],quad[3]))) != 1) return;
        for (int i = 1; i <= 3; ++i) {
            int b = quad[i], c = quad[i==1 ? 2 : 1], d = quad[i==3 ? 2 : 3];
            assert(c < d);
            if (mod(c+d-b,n) == 0) continue;
            auto [num,den] = arithmetic.rational_radius(b,c,d,test_unit);
            if (num) std::cout << n << ',' << b << ',' << c << ',' << d << ',' << num << ',' << den << '\n';
        }
    });
}

int64_t choose4(int n) { return n < 4 ? 0 : int64_t(n)*(n-1)*(n-2)*(n-3)/24; }
int horizontal(int n) { return n%2 ? 0 : n/2-1-int(n%4==0); }
void compose(int n, std::vector<int> factors) {
    // The actual polygon must divide lcm(2,3,product of supplied coprime conductors).
    int F = 1;
    for (int f : factors) { assert(f >= 2 && std::gcd(F,f) == 1); F *= f; }
    if (F%3) { factors.push_back(3); F *= 3; }
    if (F%2) { factors.push_back(2); F *= 2; }
    assert(F%n == 0);
    std::vector<int> automorphisms, parts;
    for (int f : factors) {
        int d = std::gcd(n,f);
        parts.push_back(d);
        if (d <= 2) continue;
        for (int u = 1; u < n; ++u) if (u%d == d-1 && u%(n/d) == 1%(n/d)) {
            if (u != n-1) automorphisms.push_back(u);
            break;
        }
    }
    Arithmetic arithmetic(n);
    int64_t eligible = 0, single = 0, mixed = 0;
    each_quad(n,[&](const Quad& x) {
        auto [t,s] = arithmetic.parameters(x);
        for (int u : automorphisms) if (!arithmetic.fixed(u,x,t,s)) return;
        ++eligible;
        int active = 0;
        for (int d : parts) {
            int projective_order = d/std::gcd(d,2);
            if (std::any_of(x.begin(),x.end(),[&](int k) { return k%projective_order != 0; })) ++active;
        }
        if (active == 1) ++single;
        else {
            assert(active == 2 && trapezoid(x,n));
            ++mixed;
        }
    });
    int64_t expected_single = 0, expected_mixed = 0;
    std::vector<int> sizes;
    for (int f : factors) {
        int d = std::gcd(n,std::lcm(2,f));
        sizes.push_back(d);
        int64_t rectangles = d%2 ? 0 : int64_t(d/2)*(d/2-1)/2;
        assert((choose4(d)-rectangles)%d == 0);
        expected_single += (choose4(d)-rectangles)/d;
    }
    for (size_t i = 0; i < sizes.size(); ++i) for (size_t j = i+1; j < sizes.size(); ++j) {
        assert(horizontal(sizes[i])*horizontal(sizes[j])%2 == 0);
        expected_mixed += horizontal(sizes[i])*horizontal(sizes[j])/2;
    }
    assert(eligible == single + mixed && single == expected_single && mixed == expected_mixed);
    std::cout << n << ',';
    for (size_t i = 0; i < factors.size(); ++i) {
        if (i) std::cout << ';';
        std::cout << factors[i];
    }
    std::cout << ',' << eligible << ',' << single << ',' << mixed << ',' << expected_mixed << std::endl;
}

int main(int argc, char** argv) {
    assert(argc >= 3);
    std::string mode = argv[1];
    if (mode == "proper") {
        std::cout << "polygon,prime_order_subgroups,primitive_nontrapezoid_classes,proper_field_classes\n";
        for (int i = 2; i < argc; ++i) proper(std::atoi(argv[i]));
    } else if (mode == "rational-radius") {
        std::cout << "denominator,b,c,d,radius_numerator,radius_denominator\n";
        for (int i = 2; i < argc; ++i) rational_radius(std::atoi(argv[i]));
    } else {
        assert(mode == "compose" && argc >= 4);
        std::vector<int> factors;
        for (int i = 3; i < argc; ++i) factors.push_back(std::atoi(argv[i]));
        std::cout << "polygon,factors_including_auxiliary,eligible_rotation_classes,single_factor_classes,mixed_classes,predicted_mixed_classes\n";
        compose(std::atoi(argv[2]),factors);
    }
}
