# Moment simplices and finite reflection groups

[Paper III (PDF)](../papers/03-moment-simplices/en/moment-simplices-en.pdf) · [日本語](paper-iii.ja.md) · [Claim index](../CLAIMS.md)

Paper III extends the regular-polygon incidence problem to simplices on the trigonometric moment curve. The companion matrices of simplices through a common point share a Toeplitz Hermitian form. If the form is positive definite under all cyclotomic embeddings, their group is finite. The sharp bound on the number of simplices follows from the classification of finite primitive complex reflection groups.

## Next research questions

### Complete catalogues of primitive triple intersections

The finiteness theorem in §6 reduces this problem to two specific groups, Shephard–Todd types $G_{25}$ and $G_{32}$.

1. Choose explicit unitary realizations of the groups and determine their unitary normalizers modulo scalars.
2. For each projective normalizer element choose a finite-order representative $A$. For each order-three reflection $h$ in the group with reflecting line $L$, construct the orthogonal complement of the span of $A^{-j}L$ for $0\le j<r-1$.
3. Retain the cases where this complement is a line with a cyclic unit vector $x$ for $A$. Extract the three spectra of $A,Ah,Ah^2$ and the moment vector $z_j=\langle x,A^jx\rangle$. Require distinct spectra and primitive support.
4. Identify the results modulo root-of-unity rotations and compute their exact Galois orbits, smallest denominators and multiplicities on finite sets of roots of unity.

The target is an exhaustive analogue of the [17-type binary-polyhedral catalogue](../data/binary-polyhedral-chords.csv). The normalizer argument supplies the finiteness proof, and exact matrix arithmetic can certify the enumeration.

### Other directions

| Question | Starting point | Goal |
|---|---|---|
| Pair intersections in arbitrary rank | Two interlacing spectra give a finite hypergeometric group | Translate the finite-group classification into a classification of two-simplex configurations, including infinite imprimitive families |
| Indefinite forms | The normalized common invariant form can be evaluated at embeddings where the positive-weight representation ceases to hold | Use the correspondence with Fermat-surface characters in [Paper IV](../papers/04-fermat-characters/en/fermat-characters-en.pdf) as a starting point for higher-rank signature distributions |
| Other point sets | The moment-curve argument uses distinct unit-modulus eigenvalues and cyclic vectors | Characterize the analogous common moment sets for spectra in other arithmetic classes |
| Formal verification | All constructions rely on Vandermonde identities, invariant forms, and a reflection-group classification | Formalize the reduction and finite-group criteria, and produce certificates for the finite catalogues |

The higher-rank setting also allows one to compare these incidence questions with arrangements on the boundary of moment bodies and with finite unitary representations. The rank-three and rank-four triple-point catalogues offer a concrete finite problem before those broader extensions.
