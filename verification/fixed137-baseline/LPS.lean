/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Independent LPS entry: the preserved core, actual fixed-137 girth,
single-q conditional spectrum, pure-polynomial algebra, actual Tate torsion
descent, integral base change, actual Frobenius-place existence and residue
fields, the GammaH-to-Gamma0 Hecke comparison, and actual cusp-form period
integrals. The actual normalized primitive, real-period nondegeneracy,
finite integer period basis and real spanning are now proved. The final
spectral bridge explicitly retains the parabolic-rank upper bound, actual
Hecke stability, equivariant Tate comparison, reduction, quadratic relation,
and purity as the remaining geometric inputs. Parabolic-character extension
across minus one, normal-subgroup descent and the principal-level-one base
case are proved. The rank input for GammaH reduces to the same-level principal
congruence subgroup. Actual cusp widths, the
principal cusp-count identity and divisibility of the projective index by six
are now proved. Integer/rational rank comparison reduces the remaining Betti
upper inequality to explicit character-rank and cusp-constraint bounds.
The actual coproduct C2 * C3 now has an integral edge-chain construction,
exact cusp enumeration and characters realizing every zero-sum cusp assignment
over any additive commutative target. The actual PSL2(Z) free-product equivalence
is now constructed with specified S and ST generator images; the existing cusp
word maps to the class of T. Actual SL2(Z) coset and cusp transport, equality
of minimal periods, zero-sum character extension and the cusp-constraint rank
inequality are now proved. Their Gpm/Q specialization supplies the former
hcusp input in the principal, GammaH and actual period-basis interfaces.
Connected transversals, actual edge generators, double-coset orbit counting
and a connected-graph edge inequality now supply the sharp rational character
bound for Gpm N, N >= 2. Thus the sufficient Betti upper bound is proved;
only the geometric cusp-form dimension lower bound remains in the new
principal, GammaH and actual period-basis rank interfaces.
The actual modular j function now has its elliptic-point values, polynomial
hauptmodul representation and surjectivity; evaluation at that same j is
injective and gives transcendence in the function algebra and its subalgebras.
General fixed-field lifts are supplied. The actual level-N Fricke function ring
now has genuine modularity, holomorphy and growth bounds, and is a domain. Its
canonical fraction field has the actual modular action, fixed field C(j), and
a finite Galois structure. Actual torsion q-expansions now separate Fricke
indices up to sign, identify the action kernel with Gpm, and prove the exact
Gpm-index degree. The lifted C(j)-Galois action is surjective and the image
of T has exact order N. Actual meromorphic realizations now produce genuine
finite-point and cusp places on the same field, with the required ST, S, T
stabilizers over j = 0, 1728 and infinity. For N >= 2 the S and ST images
have orders 2 and 3. Restriction to the same C(j), positive ramification
indices, normalized finite and inverse-j base places, and the actual formulas
ord(j-c) = e and ord(j) = -e at the corresponding places are now proved.
The actual Galois and modular actions preserve restrictions and ramification
indices. Analytic normalization scales multiply these indices. Every place
of the actual Fricke field now has finite residue field and degree one.
Integral-closure fibers are finite, the actual Galois and modular actions are
transitive on each fiber, and the fundamental sum of ramification times
inertia equals the exact extension degree. Each fiber cardinality times its
ramification index equals the Gpm index. Orbit-stabilizer proves that the
actual stabilizer order equals ramification. The elliptic indices are divisible
by 3 and 2 for N >= 2, and the standard cusp index is divisible by N.
The native Kahler differential module now has the actual basis d j, and
every uniformizer gives its own native differential basis. All functions have
principal divisors of finite support and degree zero. The actual Fricke field
therefore satisfies the original IsCurveOver interface. Every j-c has its exact
zero and pole fibers, each of total multiplicity equal to the Gpm index.
The actual field is finite over every transcendental parameter field C(pi).
Derivatives of valuation-ring elements have integral coefficients; local
differential order is independent of the uniformizer. Nonzero function order
n gives differential order n-1. The differential dj has order e-1 on finite
j fibers and -e-1 on the infinity fiber. A nonzero different ideal controls a
finite exceptional set, giving global finite support for dj and every nonzero
native differential. The original HasCanonicalDivisor interface is supplied;
nonzero differential divisors differ by principal divisors and have equal
degrees. Effectivity agrees with the original regular-differential subspace.
The actual global residue theorem, the numerical canonical degree 2g-2,
Riemann--Roch for every actual divisor, and the regular-differential genus
comparison are now proved. Actual regular differentials inject into weight-two
cusp forms. Together with the three ramification fibers, this supplies the
original hdimension bound for every N >= 2 without an extra assumption,
and closes the principal/subgroup rank bounds and actual real period-basis
linear independence. The actual Hecke action now preserves the original integer period lattice.
Its canonical integral endomorphism has characteristic polynomial Q^2,
where the monic integer Q is the actual cusp Hecke characteristic polynomial
for N >= 2. Actual cusp Hecke eigenvalues are therefore algebraic integers.
The original complex dual modulo this same lattice now has a concrete Tate
comparison, with division-by-r^n coordinates and actual Hecke equivariance.
An explicit injection from a further group, covering all finite-order points
and commuting with Hecke, supplies that group's comparison and intertwining.
The original arithmetic q-expansion field now has proved finite generation,
native curve structures over algebraic and complex constants, genuine Picard
groups, and an injective conorm from its original Jacobian to its complex
base-change Picard group. Principal divisors genuinely descend through that
constant extension. Finite separable divisor pushforward, pullback and the
actual field-norm formula are proved. Paths generate the full cusp-form dual,
and zero-degree point divisors surject onto the original period quotient.
Integer-residue differentials have genuine meromorphic multiplicative integrals.
Finite-order coverage of the arithmetic-to-complex Picard comparison, Abel's
two criteria and the geometric Hecke point identity remain to be proved.
The genuine Jacobian-to-period comparison, same-object reduction, quadratic
relation and purity remain open. The sharp LPS conclusion has not been proved
unconditionally.
-/
module

public import IntervalsTuran
public import IntervalsTuran.OriginalProof.Section2.LPSGirth
public import IntervalsTuran.OriginalProof.Section2.LPSLocalSpectral
public import IntervalsTuran.OriginalProof.Section2.HeckePolynomialTransfer
public import IntervalsTuran.OriginalProof.Section2.CuspHeckePolynomialBridge
public import IntervalsTuran.OriginalProof.Section2.CuspHeckeTateBridge
public import IntervalsTuran.OriginalProof.Section2.LPSReductionPlace
public import IntervalsTuran.OriginalProof.Section2.HeckeGammaZeroTransport
public import IntervalsTuran.OriginalProof.Section2.CuspHeckePeriodBridge
public import IntervalsTuran.OriginalProof.Section2.LPSActualPeriodBridge
public import IntervalsTuran.OriginalProof.Section2.ParabolicPlusMinusRank
public import IntervalsTuran.OriginalProof.Section2.GammaHPrincipalPeriodReduction
public import IntervalsTuran.OriginalProof.Section2.PrincipalBettiAssembly
public import IntervalsTuran.OriginalProof.Section2.CoprodZeroSumExtension
public import IntervalsTuran.OriginalProof.Section2.ModularFreeProduct
public import IntervalsTuran.OriginalProof.Section2.PrincipalCuspRankAssembly
public import IntervalsTuran.OriginalProof.Section2.PrincipalCharacterRankAssembly
public import IntervalsTuran.OriginalProof.Section2.AnalyticJAlgebra
public import IntervalsTuran.OriginalProof.Section2.FixedFieldLift
public import IntervalsTuran.OriginalProof.Section2.LevelNFixedField
public import IntervalsTuran.OriginalProof.Section2.LevelNExactDegree
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaces
public import IntervalsTuran.OriginalProof.Section2.LevelNEllipticActionOrders
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaceAction
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRamificationDivisibility
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCurve
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPoleCounting
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialCoordinates
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialParameters
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldJDifferentialOrders
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDivisors
public import IntervalsTuran.OriginalProof.Section2.PrincipalDimensionTheorem
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRegularFinite
public import IntervalsTuran.OriginalProof.Section2.LPSPeriodUniformizationBridge

public import IntervalsTuran.OriginalProof.Section2.JacobianPicardInjection
public import IntervalsTuran.OriginalProof.Section2.AbelPathMap
public import IntervalsTuran.OriginalProof.Section2.MeromorphicMultiplicativeIntegration
