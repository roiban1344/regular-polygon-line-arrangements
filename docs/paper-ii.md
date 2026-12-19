# Research programme for Paper II

**Galois orbits of intersections of regular-polygon line arrangements**

[日本語](paper-ii.ja.md) · [Paper I](../papers/01-even-polygons/en/even-polygons-en.pdf) · [Classification data](../data/galois-types.csv)

Paper I proves that the numbers of exterior points of multiplicities six and seven equal the corresponding interior counts with the centre excluded. What correspondence between the geometric configurations accounts for these identities? Which intersections remain inside the circle under every Galois conjugation?

## 1. The Galois action

Write $\zeta=\exp(2\pi i/n)$. For two nonparallel lines $ab,cd$ through roots of unity, the line equation of Paper I, Lemma 2.1, gives

```math
\overline P=\frac{a+b-c-d}{ab-cd},\qquad
P=a+b-ab\,\overline P.
```

Hence $P\in\mathbb Q(\zeta)$. The automorphism $\sigma_u:\zeta\mapsto\zeta^u$, with $\gcd(u,n)=1$, commutes with complex conjugation and preserves incidences (Paper I, Theorem 2.7, Lean `common_point_iff_relabel`). Define

```math
r_P=1-P\overline P,\qquad \sigma_u(r_P)=1-\lvert\sigma_u(P)\rvert^2.
```

The sign of each conjugate determines the position of the corresponding intersection relative to the unit circle. Call a point *totally interior* if all conjugates are inside, *totally exterior* if they are all outside, and *mixed* if both signs occur. Vertices and the centre are excluded from the classification and counts below.

<p align="center">
  <img src="../figures/galois-18.png" width="730" alt="A five-fold interior intersection of the 18-gon and an exterior conjugate">
</p>

## 2. Multiplicities six and seven

**Established starting case.** For the seven concurrent lines of the regular 30-gon illustrated in Paper I, the exact cyclotomic test and the chord-crossing criterion check concurrency, multiplicity and the position of every conjugate.

```sh
python3 verify/galois_examples.py
```

| $u$ (mod 30) | 1 | 7 | 11 | 13 | 17 | 19 | 23 | 29 |
|---|---|---|---|---|---|---|---|---|
| Position | outside | inside | outside | inside | inside | outside | inside | outside |

This gives a correspondence for seven-fold points whenever $n\equiv30\pmod{60}$. Embed the regular 30-gon in the regular $n$-gon and rotate the illustrated exterior point. Its orbit contains $n$ distinct seven-fold points, which exhaust the exterior count $x_7(n)=n$ of Paper I. By the table, any unit $u\equiv\pm2\pmod5$ sends this orbit inside. The noncentral interior multiplicity is at most seven and the interior count is also $n$ by Poonen and Rubinstein. Thus the Galois automorphism induces a bijection between the exterior and interior seven-fold points.

**Remaining problem.** Recover the endpoint pairs of the zero-dimensional polytopes for six and seven lines in Paper I (§§6–7), whose denominators are 30 and 60. Compute their Galois orbits modulo rotations and their interior/exterior signatures. Prove the identities $x_6=a_6$ and $x_7=a_7$ orbit by orbit, including the five rotation orbits of seven-fold exterior points when $60\mid n$. Publish a table of endpoint pairs, stabilizers and counts for every type.

## 3. Totally interior four-vertex configurations

A pair of distinct lines through a noncentral nonvertex intersection has four distinct endpoints. The common point is inside precisely when the chord endpoints alternate. Under every unit modulo the denominator, test this alternating order for the two original chords.

Represent the four vertices by normalized arcs $(g_1,g_2,g_3,g_4)/d$ with positive integers $g_i$, sum $d$ and $\gcd(g_1,g_2,g_3,g_4)=1$. Identify cyclic permutations and reversals. The chords join opposite vertices in the cyclic order.

- **Kite family.** For arcs $(t,t,\frac12-t,\frac12-t)$ with $0<t<1/2$, one chord is a diameter and the other is perpendicular to it. This symmetry is preserved by all Galois conjugations. Configurations meeting at the centre are excluded.
- **Small Galois orbits.** An exhaustive finite computation gives 30 non-kite totally interior types with orbit size at most two.

### Why the finite search is exhaustive

Let $S=\{0,a,b,c\}\subset\mathbb Z/d\mathbb Z$ be primitive, so its differences generate the cyclic group. Its affine stabilizer acts faithfully on $S$ and has order at most $24$. If its Galois orbit modulo dihedral equivalence has size $t$, the projection of the stabilizer to the multiplicative group has at least $\varphi(d)/(2t)$ elements. Consequently

```math
\varphi(d)\le48t.
```

For $t\le2$, $\varphi(d)\le96$. The elementary bound $\varphi(d)\ge\sqrt{d/2}$, obtained by multiplying the prime-power factors of $\varphi(d)$, implies $d\le2\cdot96^2$. The largest denominator with $\varphi(d)\le96$ is 420.

```sh
python3 verify/galois_types.py  # integer arithmetic batched with NumPy
```

The search uses a canonical representative under cyclic permutations and reversal. Every square unit fixes the class of an orbit of size at most two, providing a first filter. The remaining classes are checked under every unit, including the crossing condition. Excluding the centre yields 11 kite classes and 30 sporadic classes.

| Non-kite types | Count | Denominators |
|---|---:|---|
| Orbit size 1 | 10 | 6, 12, 15, 20, 24 |
| Orbit size 2 | 20 | 10, 15, 20, 30, 60 |

For each of the 20 non-kite types of orbit size two, the class is fixed by $u\equiv\pm1\pmod5$ and exchanged with its partner by $u\equiv\pm2\pmod5$. In this sense, the small non-kite orbits are described by the subgroups associated with $\mathbb Q$ and $\mathbb Q(\sqrt5)$; the coordinates of the vertices themselves lie in cyclotomic fields.

<p align="center">
  <img src="../figures/totally-interior-types.png" width="730" alt="The 30 non-kite totally interior configurations with Galois orbit size at most two">
</p>

The type with denominator 15 and arc lengths $(1,2,4,8)$ has vertices $\{0,1,3,7\}$, a translate of $\{1,2,4,8\}$. Multiplication by two visibly permutes the latter set. The relation to finite geometry is another direction to investigate.

## 4. Conjectures for the unrestricted classification

**Conjecture A.** Every non-kite totally interior four-vertex configuration has Galois orbit size at most two modulo dihedral equivalence.

A proof would reduce the unrestricted classification to §3. The next task is to convert the types of chord pairs into counts of distinct points, accounting for multiplicities.

Let $T(n)$ be the number of noncentral totally interior intersection points, and $T_k(n)$ the count of multiplicity $k$. For even $n\ge4$, the proposed formulas are

```math
\begin{aligned}
T(n)={}&\frac{n(n-2)}4-\frac n2\delta_4\\
 &+n(\delta_6+2\delta_{10}+2\delta_{12}+2\delta_{20}
 +\delta_{24}+4\delta_{30}+4\delta_{60}),\\
T_3(n)={}&2n(\delta_{12}+\delta_{20}+\delta_{30}),\\
T_4(n)={}&n(\delta_{24}+2\delta_{30}-2\delta_{60}),\\
T_5(n)={}&2n\delta_{60}.
\end{aligned}
```

We also conjecture $T_k=0$ for $k\ge6$, $T_2=T-T_3-T_4-T_5$, and $T=6n\delta_{15}$ for odd $n$. The term $\delta_{20}$ is of particular interest because it is absent from the intersection-count formulas of Paper I. These formulas are conjectural pending the general classification and the treatment of coincident chord-pair intersections.

### Routes to a proof

1. Express the ratios of products of chord lengths as elements of the real cyclotomic field, using squared lengths. By Ptolemy's theorem, the product for the crossing pair is larger than the product for either of the other two pairings. Total interiority forces both squared ratios to have every conjugate greater than one. Use norms of cyclotomic units to obtain restrictions on the prime divisors of primitive denominators.
2. Represent normalized four-vertex configurations on a three-dimensional torus. Fourier coefficients of uniform measures on Galois orbits are evaluated by Ramanujan sums. A test function supported outside the crossing region may force an integer linear relation of small denominator whenever the entire orbit lies in the crossing region.
3. Classify the resulting lower-dimensional subtori and reduce to the kite family and finitely many candidates. Effective equidistribution, orbits close to the boundary, and completeness of the dimension reduction are the main proof problems.
4. Once Conjecture A is proved or a counterexample is found, resolve duplicate point counts using the full sets of incident lines. Check the proposed formulas coefficient by coefficient.

## 5. Milestones and paper structure

| Stage | Completion condition |
|---|---|
| A. High multiplicity | Table of conjugates and geometric proof of the six- and seven-fold correspondences |
| B. Small orbits | Finiteness lemma, exact classification data, treatment of kites and the centre, subgroup description |
| C. Unrestricted orbits | Proof of Conjecture A, or a counterexample and a refined conjecture, including the prime-power and lower-dimensional cases |
| D. Counts | Proof of multiplicity counts, or partial results with explicit hypotheses and ranges |
| E. Formalization and publication | Extend the existing Galois formalization, verify finite-classification certificates in Lean, and reconcile figures, tables and the manuscript |

Stages A and B provide the initial theorem structure of Paper II. Stages C and D determine the scope of the unrestricted result. The classification of totally exterior points and the distribution of the proportion of interior conjugates are further questions.
