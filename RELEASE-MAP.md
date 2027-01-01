# Theorem guide and dependency map · v1.30.0

This guide follows the mathematical development from v1.10.0 through v1.30.0. Each heading points to declarations in the bundled Lean sources. Names are relative to the namespaces in the linked files. The numbered stages describe the development of the proofs within this release.

For a short route through the main result, read [the all-prime arithmetic formula](level23/Level23/IndexEuler.lean), [the theta construction](level23/Level23/FamTheorem.lean), [the unitary realization](level23/Level23/UniTheorem.lean), [the three types](level23/atlas125/UniversalFamily.lean) and [the two final theorems](level23/bridge130/SignedFamily.lean). The last two stages use the same class field theory input as the theta construction.

## What the status labels mean

| Label | Scope of the claim |
|---|---|
| **Direct** | Lean proves the statement from its stated mathematical hypotheses using the project sources and their pinned library dependencies. |
| **External proof** | A proof export supplies an additional theorem through kernel replay. The final statement discharges the indicated intermediate premise. A build of the local aggregate alone omits this step. |
| **Conditional** | The implication is proved. Applying it in the proposed generality would require mathematical input that this release does not provide. |
| **Source inspection** | A comparison of text, configuration or import lists. This carries no claim of Lean verification of the external result. |

The distinction is about the route to a result, independent of the usual Lean axiom audit. A hypothesis bound in the type of a theorem never appears as an additional axiom in that audit. The [HeckeArtin replay](level23/research/ReplayHA.lean) and the [class field theory comparison](level23/private23/ClassTransfer.lean) use material from [OpenAI Math 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) distributed through the [MIT verification archive](https://math.mit.edu/~drew/erh/). The separate ExtendedRiemannHypothesis replay concerns the earlier level-23 zero theorem. The route from class field theory to the cubic automorphic models uses unramified reciprocity. The separate analytic applications in v1.12.0 use the exported Artin L-function theorem.

### Conventions

For a positive odd integer $m$, write

$$
f_m(t)=t^3-t-m,\qquad \Delta_m=4-27m^2=a^2D,\qquad D\text{ squarefree},\qquad N=|D|.
$$

Let $F=\mathbb Q[t]/(f_m)$, $E=\mathbb Q(\sqrt D)$ and $L$ be the splitting field. Put $\Gamma_m=\operatorname{Gal}(L/\mathbb Q)\simeq S_3$ and write $q_m:G_{\mathbb Q}\twoheadrightarrow\Gamma_m$ for restriction. With **arithmetic** Frobenius, the local denominator is

$$
P_{\rho,p}(T)=\det(1-T\rho(g)\mid V^{I_p}),\qquad g=\text{a lift of }\operatorname{Frob}_p.
$$

The local Euler factor is its reciprocal at $T=p^{-s}$. A comparison on an $\ell$-adic realization uses $p\ne\ell$, including primes ramified in $L$. This imposes no crystalline comparison at $p=\ell$. Statements quantified over field maps are applied when such maps are supplied. There is no implicit choice of an embedding of every field into $\mathbb C$.

## I. From the eta product to a unitary representation

### v1.10.0 · Level 23 and induction

**Direct.** [WeightOne · `level23`](level23/Level23/WeightOne.lean) packages the normalized weight-one form $\eta(z)\eta(23z)$, exact Artin conductor $23$ and the realization of the two-dimensional augmentation summand by induction of an order-three character. The statement includes an entire completed function with reflection and an Euler product on $\Re s>1$. Its archimedean factors are $\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)$. The modular weight is one. The associated degree-zero Artin realization has weight zero.

### v1.11.0 · The conductor and the index-prime correction

**Direct.** [AllCubics · `all_negative_cubics`](level23/Level23/AllCubics.lean) gives odd irreducible induction for a monic integral cubic irreducible over $\mathbb Q$ with negative discriminant. Its final conductor and relative unramifiedness clauses assume a squarefree polynomial discriminant. For the special family $f_m$, [ConductorOdd · `conductor_all`, `unbounded_conductors`](level23/Level23/ConductorOdd.lean) give conductor $N$ and unboundedness even when a square factor occurs.

[IndexEuler · `all_factors_explicit`](level23/Level23/IndexEuler.lean) distinguishes three cases. Away from $\Delta_m$ the prime-field root count gives the trace after subtracting one. At $p\mid N$ the denominator is $1-T$. At $p\mid\Delta_m$ with $p\nmid N$ it is $(1-T)^2$ if $D$ is a square modulo $p$ and $1-T^2$ otherwise. [FamExamples · `contrast_index`](level23/Level23/FamExamples.lean) later illustrates this distinction with $m=115,127$ at $p=11$.

### v1.12.0 · Higher ranks

**Direct.** [LocalInduction · `det_formula`](level23/Level23/LocalInduction.lean) computes the determinant on inertia invariants. [ArtinEnvelope · `rational_envelope`](level23/Level23/ArtinEnvelope.lean) constructs permutation summands. Distinguish the abstract examples in [HigherRank · `every_rank`](level23/Level23/HigherRank.lean) from the Galois examples in [KummerFamily · `rank`, `absolute_card`, `unbounded`](level23/Level23/KummerFamily.lean). For odd primes $q$, the latter use the splitting field of $X^q-2$, dimension $q-1$ and image order $q(q-1)$.

**External proof.** [HeckeArtin · `cubic_euler`, `unbounded_rank`](level23/research/HeckeArtin.lean) attach analytic conclusions to these families. The analytic condition gives holomorphy and nonvanishing off the critical line in the open strip. It allows poles on the critical line. These results do not construct cuspidal representations of every rank.

### v1.13.0 · Ideles and the adelic lift

**Direct.** [AdelicCorrespondence · `level23`, `completed_product`](level23/Level23/AdelicCorrespondence.lean) gives the comparison from the adelic Hecke operators. [AutomorphicWhittaker · `model_injective`](level23/Level23/AutomorphicWhittaker.lean) proves injectivity on the algebraic span of right translates.

**External proof.** The product over primes of $E$ above a rational prime cannot by itself distinguish the two conjugate characters. [ClassTransfer · `oriented_reciprocity`](level23/private23/ClassTransfer.lean) fixes the orientation at individual prime ideals. [IdelicResults · `local_oriented`, `local_opposite`, `arithmetic_correspondence`](level23/private23/IdelicResults.lean) identifies both inductions and their common product.

### v1.14.0 · The Petersson realization

**Direct.** [LatticeQuotient · `quotient_volume`, `quotient_invariant`, `petersson_quotient`](level23/Level23/LatticeQuotient.lean) constructs the finite positive quotient measure modulo the rational group and the centre. [PeterssonL2 · `realize_cuspidal`, `realize_translate`](level23/Level23/PeterssonL2.lean) places the Hilbert completion in the cuspidal closure and checks translation on the dense model. [UnitaryStrong · `joint`](level23/Level23/UnitaryStrong.lean) gives joint continuity.

### v1.15.0 · The distinguished line

**Direct.** [Dimension23 · `dimension_one`, `normalized_unique`](level23/Level23/Dimension23.lean) concerns the weight-one character space at this level. [PeterssonSimple · `unique_type`, `hilbert_irreducible`](level23/Level23/PeterssonSimple.lean) proves irreducibility of the generated representation against closed invariant subspaces. This multiplicity argument is specific to the indicated space.

### v1.16.0 · Reconstruction from matrix coefficients

**Direct.** [GlobalCoefficient · `global_explicit`, `cyclic_coefficient`](level23/Level23/GlobalCoefficient.lean) computes the normalized cyclic matrix coefficient as an archimedean term times a product over finite places. [UnitaryReconstruction · `global_reconstruction`](level23/Level23/UnitaryReconstruction.lean) identifies the representation with its chosen cyclic vector. [UnitaryFullAction · `full_intertwining`](level23/Level23/UnitaryFullAction.lean) verifies equivariance for the restricted tensor product. The uniqueness includes the vector normalization.

### v1.17.0 · The finite principal series

**Direct.** [PSAllPrimes · `good_prime`, `bad_prime`, `interchange`, `all_primes`, `level23_models`](level23/Level23/PSAllPrimes.lean) treats both orders of the inducing characters locally, including at $23$. The sum of their conductor exponents is one there and zero elsewhere. The global normalized intertwiner uses the chosen reference vectors. The alternate ordering at $23$ is also compared separately.

### v1.18.0 · The three geometric points

**Direct.** [HZeroTheorem · `level23_h0`](level23/Level23/HZeroTheorem.lean) constructs the three points for $m=1$ and compares every simple subrepresentation of functions on those points with a cuspidal unitary model of the same degree. Constants yield the trivial character and the augmentation plane yields the eta representation. The theorem includes ordinary and completed functions. [HZeroCusp · `cusp_occurrence`](level23/Level23/HZeroCusp.lean) checks equivariant occurrence on the completion.

**Conditional.** [HZeroConditional · `conditional_reciprocity`](level23/Level23/HZeroConditional.lean) requires semisimplicity, descent of idempotents and representation-theoretic and analytic comparison data. The concrete $H^0$ result uses functions on a finite geometric point set.

## II. All positive odd parameters

### v1.19.0 · The theta forms and a sharp coefficient bound

**External proof.** [FamilyTransfer · `family_system`](level23/family119/FamilyTransfer.lean) supplies the class transfer used by [FamilyReciprocity · `family119`](level23/family119/FamilyReciprocity.lean). [FamTheorem · `ThetaReciprocity`, `InfiniteFamily`](level23/Level23/FamTheorem.lean) specifies a normalized cuspidal weight-one Hecke eigenform of level $N$, exclusion from the old space, comparison of both $L$-functions, an adelic lift and a linearly independent sequence with strictly increasing levels. The level is determined by the squarefree part of the discriminant. Write $a_m(n)$ for the integer coefficient at index $n$.

**Direct.** For $n>0$ the arithmetic coefficients satisfy

$$
3a_m(n)^2\le 4n,\qquad
3a_m(n)^2=4n\iff n=3\ \text{ and }\ 3\mid m.
$$

Moreover $a_m(n)^2>n$ exactly when $n\in\{3,15\}$ and $n\mid m$. See [FamConstantSharp · `square_sharp`, `square_sharp_of_discr`, `square_exceptions_of_discr`](level23/Level23/FamConstantSharp.lean). [DescentScalar · `system_over_base`](level23/Level23/DescentScalar.lean) treats simultaneous descent of a finite complete system of orthogonal idempotents over an algebraically closed base by a common equivariant change of basis. A given embedded image need not descend unchanged.

### v1.20.0 · All finite local models of the generated family

**External proof.** [AutomorphicFamily · `unitary_irreducible`, `local_classification`, `uniform120`](level23/uniform120/AutomorphicFamily.lean) uses the same systems. For local characters $\alpha,\beta$, the model condition is equivalent to their product giving the central character and the product of their Euler polynomials giving the prescribed denominator. At $p\mid N$ the pair consists of $1$ and the local central character, in either order. The [full statement in UniTheorem](level23/Level23/UniTheorem.lean) includes a normalized embedding in the cuspidal Hilbert space, a Hardy model at infinity, local conductors and a restricted tensor decomposition. The classification is relative to the project's `HasModel` predicate.

### v1.21.0 · The cubic field

**External proof.** [GeometricFamily · `family_h0_reciprocity`, `family_cycles`, `family_value_one`](level23/geometric121/GeometricFamily.lean) gives the individual partners for simple subobjects, comparison for every complex embedding, and for the plane partner $\pi_m$,

$$
\zeta_F(s)=\zeta(s)L(s,\pi_m)\quad(\Re s>1),
\qquad L(1,\pi_m)=\frac{2\pi h_F R_F}{\sqrt N}>0.
$$

Here $h_B,R_B$ denote the class number and regulator of $B$. The uniqueness clause in `family_h0_reciprocity` concerns the projector with the specified image in the three-point model.

**Direct.** [GeoBridgeGeometry · `geometric_degree_zero`](level23/Level23/GeoBridgeGeometry.lean) constructs a projector over a number field for simple constituents of degree-zero functions attached to a number field. This supplies a common algebraic model for the realizations.

### v1.22.0 · The splitting field and its subfields

**External proof.** [SplittingFamily · `splitting_h0_reciprocity`, `all_planes`, `subfield_reciprocity`](level23/splitting122/SplittingFamily.lean) covers the six-point regular action and intermediate fields. All embedded copies of the standard plane use one partner. The same file gives `splitting_dedekind_product` on $\Re s>1$ and `splitting_class_numbers`,

$$
\zeta_L(s)=\zeta(s)L(s,\chi_D)L(s,\pi_m)^2,\qquad
R_Lh_L=h_E(R_Fh_F)^2.
$$

The square reflects the multiplicity of the standard type in the regular representation.

**Direct.** [SplBridgePackage · `artin_compatible`](level23/Level23/SplBridgePackage.lean) supplies arithmetic compatibility data in arbitrary rank under the stated continuity, finite-image and coefficient hypotheses. Constructing those data does not supply an automorphic partner in arbitrary rank.

### v1.23.0 · Every irreducible of the fixed finite quotient

**External proof.** [UniversalFamily · `universal123`, `finite_set123`](level23/atlas125/UniversalFamily.lean) treats characteristic-zero irreducibles whose action factors through $q_m$, and simple constituents in finite permutation models with the same restriction. The latter theorem supplies a descended projector.

**Direct.** [UniqArtTrace · `single_trace`](level23/Level23/UniqArtTrace.lean) distinguishes the three types by one complex conjugation. The traces $1,-1,0$ correspond to the trivial, sign and standard representations. Both representations must factor through the **same quotient**.

### v1.24.0 · All nonnegative cyclotomic powers

**External proof.** [TateFamily · `tate124`](level23/atlas125/TateFamily.lean) fixes the type for an irreducible representation over an algebraic extension of $\mathbb Q$ factoring through $q_m$. Its [tower](level23/Level23/CellUniform.lean) compares all nonnegative powers $j$ with one partner. Twisting changes $P_p(T)$ into $P_p(p^jT)$ and translates the ordinary and completed functions by $s\mapsto s-j$ in the convention that shifts the whole scale. The comparison uses absolute inertia invariants.

### v1.25.0 · Projective point counts, traces and poles

**External proof.** [ProjectiveFamily · `projective125`, `zeta125`, `product125`](level23/atlas125/ProjectiveFamily.lean) compares the graded model with automorphic factors and treats projective point counts over the three fields $E,F,L$. [FibreFamily · `point_determinant125`](level23/atlas125/FibreFamily.lean) and [TraceFamily · `point_trace125`](level23/atlas125/TraceFamily.lean) identify the determinant and all positive-power traces on inertia invariants for the splitting-field model with the local denominator and the counts over finite extensions. The completed splitting-field product

$$
\prod_{j=0}^{r}\Lambda_L(s-j)
$$

has simple poles at $0,r+1$ and double poles at the integers $1,\ldots,r$. The declarations `poles125` and `double_poles125` give the leading terms via punctured limits. These results concern an explicit graded Artin–Tate model. Identifying that model canonically with a general étale cohomology functor remains open here.

**Direct.** [CellRecovery · `finite_test`, `finite_polynomial`](level23/Level23/CellRecovery.lean) gives a separate finite test at a fixed prime. For two number fields it suffices to compare the counts through the larger field degree to recover equality of the residue-degree multisets. The individual ramification indices are outside this conclusion.

## III. Arbitrary-rank reductions and the signed cubic theorem

### v1.26.0 · Which Frobenius and which completion?

**Direct.** [Check126Convention · `witness`, `conductor`](level23/Level23/Check126Convention.lean) constructs a cubic character using reduction modulo seven. Its values on an arithmetic Frobenius at two and on the inverse are distinct. Keeping $Q^{s/2}$ unshifted instead of using $Q^{(s-w/2)/2}$ introduces the multiplier $Q^{w/4}$ for $Q>0$.

**Source inspection.** The [inventory](level23/bridge130/sources.txt) estimates 36,681 project modules in the import closure of the [strong Artin challenge solution, OpenAI Math 389](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/Challenges/StrongArtin.lean). The [scanner](level23/bridge130/sources.py) compares source text and metadata. No conclusion in this release imports the 389 solution. Its public statement compares the unramified locus and Satake data at good places. The local input below also requires the bad factors, conductor and archimedean normalization. The [internal analytic formulation](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/GlobalLanglandsGroup/Analytic.lean) uses separate definitions whose compatibility would require proof.

### v1.27.0 · The weight-zero reduction

**Direct.** [Rank127Theorem · `artin_tate`](level23/Level23/Rank127Theorem.lean) treats a nonzero continuous irreducible finite-image representation of $G_{\mathbb Q}$ over an algebraically closed field of characteristic zero, with the specified $T_1$ endomorphism topology. It produces a finite Galois quotient, a number field of coefficients and a projector. For each embedding and candidate, [Rank127Reduction · `tower_iff`](level23/Level23/Rank127Reduction.lean) identifies the tower comparison with its weight-zero input under the parity hypothesis.

**Conditional.** `from_strong_artin` uses [Rank127Input · `StrongArtin`, `WeightZero`](level23/Level23/Rank127Input.lean). This requires a catalogue with meromorphic continuation and a weight-zero partner of the right rank, with all finite factors, level and archimedean scale. The finite comparison asks for one prime and one lift above each rational prime. The conductor in this reduction uses a finite product with rational exponents. Integrality of all Artin conductors is outside the result.

**External proof.** [RankFamily · `cubic_zero127`, `cubic_tower127`](level23/bridge130/RankFamily.lean) supplies the comparison for the cubic quotient independently of the general strong Artin input.

### v1.28.0 · Density and simple graded subquotients

**Direct.** For a surjection onto a finite group $\Gamma$ and a map $\mathbb Z_\ell\to k$ to a characteristic-zero field, [Span128Cyclo · `cyclo_dense`](level23/Level23/Span128Cyclo.lean) proves density in $\Gamma\times k^\times$ for the component indicators and the two Laurent coordinates. [Span128Simple · `classify`](level23/Level23/Span128Simple.lean) gives a unique integer exponent for an irreducible regular action. [Span128Theorem · `graded_classify`](level23/Level23/Span128Theorem.lean) bounds the exponent on simple subquotients of a finite nonnegative grading. The density assertion concerns this explicit group.

### v1.29.0 · Simplicity and scalar extension

**Direct.** [Simple129Regular · `realization_iff`, `regular_simple`, `regular_lift`](level23/Level23/Simple129Regular.lean) relates categorical simplicity to irreducibility for a full faithful realization preserving zero morphisms with essential image closed under subobjects. It applies to restriction of regular representations along a dense map. [Simple129Schur · `closed_test`](level23/Level23/Simple129Schur.lean) tests absolute irreducibility in finite dimension by irreducibility and a scalar commutant. [Simple129Adic · `one_prime`](level23/Level23/Simple129Adic.lean) compares scalar extensions and twists of one representation. Applying this argument to a general compatible system would first require a common model.

### v1.30.0 · Two cubic theorems and a conditional criterion

**External proof.** [SignedFamily · `signed130`](level23/bridge130/SignedFamily.lean) starts with a simple object in [`CategoryAt`](level23/Level23/Rec130Cubic.lean), the full subcategory of $\Gamma_m\times k^\times$ representations regular in the specified coordinates, with $k$ of characteristic zero. It gives a unique $j\in\mathbb Z$ such that the action has the form $t^j\rho(\gamma)$ with $\rho$ irreducible. The unique type is one of trivial, sign or standard. The [signed local comparison](level23/Level23/Rec130Signed.lean) and [analytic shift](level23/Level23/Rec130Shift.lean) yield

$$
P_{X_\ell,p}(T)=P_{\pi,p}(p^jT),\qquad L(X,s)=L(s-j,\pi),\qquad
\Lambda(X,s)=\Lambda(s-j,\pi).
$$

The first equality uses $\mathbb Z_\ell\to k$, $k\to\mathbb C$ and $p\ne\ell$. The global identities use meromorphic normal forms, with the conductor scale translated too. Uniqueness concerns the exponent and the type in this family.

The second theorem [`subquotient130`](level23/bridge130/SignedFamily.lean) takes an actual simple quotient $M/N'$ of a subrepresentation of $\bigoplus_{a=0}^r (\tau\circ q_m)\chi_\ell^a$. It recovers a unique pair of an index $0\le j\le r$ and a finite-quotient action on that quotient space. No initial projector is required. This is the bounded grading version of the comparison.

**Direct.** [Rec130Rigidity · `rigidity`](level23/Level23/Rec130Rigidity.lean) identifies two finite-dimensional representations with equal characters in algebraically closed characteristic zero if one is irreducible. [Rec130Moments · `scaled`](level23/Level23/Rec130Moments.lean) recovers a reciprocal characteristic polynomial from the first $d$ power traces for matrices of size at most $d$, allowing a scale factor.

**Conditional.** [Rec130Conclusion · `simple_reciprocity`](level23/Level23/Rec130Conclusion.lean) uses the categorical hypotheses above and [`TraceMatch`](level23/Level23/Rec130Blocks.lean). The latter supplies positive-rank unitary cuspidal candidates in a catalogue with meromorphic continuation, group representations whose continuous character sum agrees on a dense set, local moment comparisons at **every prime**, and compatibility of the entire completion scale. The group character and local moment conditions are separate hypotheses. The conclusion forces one candidate and identifies its representation and shifted functions. Constructing those inputs for arbitrary motives, and proving the required properties of their realizations, remain open in this project.
