module

/-
Portions copyright (c) 2026 QudeLeap. Released under Apache 2.0.
Quaternion coordinates, finite enumeration and reduction are adapted from
QudeLeap/Lean-QECert at c0ff74952c65b48e2ba5430fc4dfa4459d120440.
The corresponding sources and licence are in IntervalsTuran/OriginalProof/Vendor/QECertTheta.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Find
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The spectrum of the LPS Cayley graphs

Theorem 4.1 of Lubotzky, Phillips and Sarnak (1988) concerns two distinct primes
`p` and `q`, both congruent to one modulo four. A Legendre symbol of +1 or −1
forces distinctness. The vertices are PSL₂ or PGL₂ over the field of order `q`.
Each integral quaternion of norm `p` with positive odd real part gives one
right-Cayley label. Repeated labels and loops contribute with their multiplicities.

The matrix below uses a fixed splitting of the Hamilton quaternions. A single
change of basis conjugates all of these matrices to formula (2.1) of the paper.
The predicate `represents` specifies each group element by its projective
matrix. In the square branch the natural map from PSL₂ to PGL₂ is injective.
-/

@[expose] public section

open scoped MatrixGroups BigOperators

namespace QEC.Coding.TannerLiftedProduct

/-- Integral quaternion coordinates used by the LPS construction. -/
structure LPSQuaternion where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

/-- The integral reduced norm `a²+b²+c²+d²`. -/
def LPSQuaternion.norm (t : LPSQuaternion) : ℤ :=
  t.a ^ 2 + t.b ^ 2 + t.c ^ 2 + t.d ^ 2

/-- A product-coordinate equivalence used to enumerate integral quaternions
inside a finite box. -/
def lpsQuaternionEquivTuple :
    LPSQuaternion ≃ (((ℤ × ℤ) × ℤ) × ℤ) where
  toFun t := (((t.a, t.b), t.c), t.d)
  invFun x := ⟨x.1.1.1, x.1.1.2, x.1.2, x.2⟩
  left_inv t := by cases t; rfl
  right_inv x := by rcases x with ⟨⟨⟨a, b⟩, c⟩, d⟩; rfl

/-- Integer coordinates large enough to contain every norm-`p` quaternion. -/
noncomputable def lpsQuaternionCoordinateRange (p : ℕ) : Finset ℤ :=
  Finset.Icc (-(p : ℤ)) (p : ℤ)

/-- The finite four-dimensional coordinate box `[-p,p]^4`. -/
noncomputable def lpsQuaternionBox (p : ℕ) : Finset LPSQuaternion :=
  let r := lpsQuaternionCoordinateRange p
  (((r.product r).product r).product r).map
    lpsQuaternionEquivTuple.symm.toEmbedding

/-- The source normalization for the `p+1` LPS quaternion representatives. -/
def LPSQuaternion.IsNormalizedAt (p : ℕ) (t : LPSQuaternion) : Prop :=
  t.norm = p ∧ 0 < t.a ∧ Odd t.a

noncomputable instance (p : ℕ) (t : LPSQuaternion) :
    Decidable (t.IsNormalizedAt p) :=
  Classical.propDecidable _

/-- The finite normalized shell used to label `S_{p,q}`. -/
noncomputable def lpsQuaternionShell (p : ℕ) : Finset LPSQuaternion :=
  (lpsQuaternionBox p).filter (LPSQuaternion.IsNormalizedAt p)

variable {p : ℕ}

/-- The fixed finite direction type at degree prime `p`. -/
abbrev LPSGeneratorIndex (p : ℕ) :=
  {t // t ∈ lpsQuaternionShell p}

noncomputable instance : Fintype (LPSGeneratorIndex p) :=
  Fintype.ofFinset (lpsQuaternionShell p) fun _ => Iff.rfl

/-- Finite encoded pair test for the quaternion residue coordinates. -/
def lpsResiduePairCandidate (q n : ℕ) : Prop :=
  n < q ^ 2 ∧
    ((n / q : ℕ) : ZMod q) ^ 2 + ((n % q : ℕ) : ZMod q) ^ 2 + 1 = 0

instance (q : ℕ) : DecidablePred (lpsResiduePairCandidate q) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem exists_lpsResiduePairCandidate (q : ℕ) [Fact q.Prime] :
    ∃ n, lpsResiduePairCandidate q n := by
  let : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨x, y, hxy⟩ := ZMod.sq_add_sq q (-1)
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  refine ⟨x.val * q + y.val, ?_, ?_⟩
  · have hx' : x.val + 1 ≤ q := by omega
    calc
      x.val * q + y.val < x.val * q + q := by omega
      _ = (x.val + 1) * q := by ring
      _ ≤ q * q := Nat.mul_le_mul_right q hx'
      _ = q ^ 2 := by ring
  · have hDiv : (x.val * q + y.val) / q = x.val := by
      rw [Nat.add_div (by omega)]
      simp [Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy, Nat.not_le_of_lt hy, Nat.mul_div_cancel _ hq]
    have hMod : (x.val * q + y.val) % q = y.val := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt hy]
    rw [hDiv, hMod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination hxy

/-- A finite search with erased existence proof, using a real decidable predicate. -/
def lpsEffectiveResiduePairIndex (q : ℕ) [Fact q.Prime] : ℕ :=
  Nat.find (exists_lpsResiduePairCandidate q)

/-- First coordinate of the least encoded solution of x² + y² = −1. -/
def lpsEffectiveResidueX (q : ℕ) [Fact q.Prime] : ZMod q :=
  (lpsEffectiveResiduePairIndex q / q : ℕ)

/-- Second coordinate of the same solution of x² + y² = −1. -/
def lpsEffectiveResidueY (q : ℕ) [Fact q.Prime] : ZMod q :=
  (lpsEffectiveResiduePairIndex q % q : ℕ)

/-- Computed finite-field coordinates satisfying `x²+y²+1=0`. -/
def lpsResidueX (q : ℕ) [Fact q.Prime] : ZMod q :=
  lpsEffectiveResidueX q

/-- Second splitting coordinate of the quaternion matrix. -/
def lpsResidueY (q : ℕ) [Fact q.Prime] : ZMod q :=
  lpsEffectiveResidueY q

/-- The LPS matrix attached to an integral quaternion, reduced modulo `q`. -/
def lpsQuaternionMatrix
    (q : ℕ) [Fact q.Prime]
    (t : LPSQuaternion) : Matrix (Fin 2) (Fin 2) (ZMod q) :=
  let a : ZMod q := t.a
  let b : ZMod q := t.b
  let c : ZMod q := t.c
  let d : ZMod q := t.d
  let x := lpsResidueX q
  let y := lpsResidueY q
  !![a + b * x + d * y, -b * y + c + d * x;
     -b * y - c + d * x, a - b * x - d * y]

end QEC.Coding.TannerLiftedProduct

namespace LPS1988.Palomar

open QEC.Coding.TannerLiftedProduct

/-- The element `g` is the projective class of the explicit two-by-two matrix of `t`. -/
def represents (q : ℕ) [Fact q.Prime] (t : LPSQuaternion) (g : PGL(2, ZMod q)) : Prop :=
  ∃ M : GL (Fin 2) (ZMod q), M.val = lpsQuaternionMatrix q t ∧ Matrix.ProjGenLinGroup.mk M = g

/-- Right-Cayley adjacency on real functions, summing separately over every quaternion label. -/
noncomputable def adjacency {p : ℕ} {G : Type} [Group G] (label : LPSGeneratorIndex p → G) :
    Module.End ℝ (EuclideanSpace ℝ G) where
  toFun f := WithLp.toLp 2 (fun x => ∑ t, f (x * label t))
  map_add' f g := by
    ext x
    change (∑ t, (f (x * label t) + g (x * label t))) = _
    exact Finset.sum_add_distrib
  map_smul' c f := by
    ext x
    change (∑ t, c * f (x * label t)) = c * ∑ t, f (x * label t)
    exact (Finset.mul_sum ..).symm

/-- In the quadratic-residue branch the labels generate PSL₂, the top eigenvalue is simple,
and every other eigenvalue of the labelled adjacency has absolute value at most 2√p. -/
theorem psl_ramanujan (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hχ : legendreSym q p = 1) :
    (lpsQuaternionShell p).card = p + 1 ∧
    ∃ label : LPSGeneratorIndex p → PSL(2, ZMod q),
      (∀ t g, represents q t.val (Matrix.ProjectiveSpecialLinearGroup.toPGL g) ↔ g = label t) ∧
      Subgroup.closure (Set.range label) = ⊤ ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (adjacency label) μ → μ ≠ (p : ℝ) + 1 →
        |μ| ≤ 2 * Real.sqrt p) ∧
      Module.finrank ℝ (Module.End.eigenspace (adjacency label) ((p : ℝ) + 1)) = 1 := by
  sorry

/-- In the quadratic-nonresidue branch the labels generate PGL₂, both extremal eigenvalues
are simple, and all remaining eigenvalues satisfy the same Ramanujan bound. -/
theorem pgl_ramanujan (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hχ : legendreSym q p = -1) :
    (lpsQuaternionShell p).card = p + 1 ∧
    ∃ label : LPSGeneratorIndex p → PGL(2, ZMod q),
      (∀ t g, represents q t.val g ↔ g = label t) ∧
      Subgroup.closure (Set.range label) = ⊤ ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (adjacency label) μ →
        μ ≠ (p : ℝ) + 1 → μ ≠ -((p : ℝ) + 1) → |μ| ≤ 2 * Real.sqrt p) ∧
      Module.finrank ℝ (Module.End.eigenspace (adjacency label) ((p : ℝ) + 1)) = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace (adjacency label) (-((p : ℝ) + 1))) = 1 := by
  sorry

end LPS1988.Palomar
