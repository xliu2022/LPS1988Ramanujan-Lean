module

public import Mathlib.Order.Lattice.Nat
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaper

/-! # Proofs of the square and nonsquare branches of LPS Theorem 4.1 -/

@[expose] public section
open scoped MatrixGroups BigOperators

namespace LPS1988.Palomar

open QEC.Coding.TannerLiftedProduct

/-- Least encoding of a pair of residues satisfying `x² + y² + 1 = 0`. -/
noncomputable def splittingIndex (q : ℕ) : ℕ :=
  sInf {n : ℕ | n < q ^ 2 ∧
    ((n / q : ℕ) : ZMod q) ^ 2 + ((n % q : ℕ) : ZMod q) ^ 2 + 1 = 0}

/-- Reduction of the quaternion at the fixed splitting coordinates modulo `q`. -/
noncomputable def generatorMatrix (q : ℕ) (t : LPSQuaternion) :
    Matrix (Fin 2) (Fin 2) (ZMod q) :=
  let a : ZMod q := t.a
  let b : ZMod q := t.b
  let c : ZMod q := t.c
  let d : ZMod q := t.d
  let x : ZMod q := (splittingIndex q / q : ℕ)
  let y : ZMod q := (splittingIndex q % q : ℕ)
  !![a + b * x + d * y, -b * y + c + d * x;
     -b * y - c + d * x, a - b * x - d * y]

/-- The element `g` is the projective class of the explicit two-by-two matrix of `t`. -/
def represents (q : ℕ) [Fact q.Prime] (t : LPSQuaternion) (g : PGL(2, ZMod q)) : Prop :=
  ∃ M : GL (Fin 2) (ZMod q), M.val = generatorMatrix q t ∧ Matrix.ProjGenLinGroup.mk M = g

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

open IntervalsTuran.OriginalProof.Section2

private theorem splittingIndex_eq (q : ℕ) [Fact q.Prime] :
    splittingIndex q = lpsEffectiveResiduePairIndex q := by
  let s : Set ℕ := {n | lpsResiduePairCandidate q n}
  have hs : s.Nonempty := exists_lpsResiduePairCandidate q
  change sInf s = Nat.find (exists_lpsResiduePairCandidate q)
  exact le_antisymm (Nat.sInf_le (s := s) (Nat.find_spec (exists_lpsResiduePairCandidate q)))
    (Nat.find_min' _ (Nat.sInf_mem hs))

private theorem generatorMatrix_eq (q : ℕ) [Fact q.Prime] (t : LPSQuaternion) :
    generatorMatrix q t = lpsQuaternionMatrix q t := by
  unfold generatorMatrix lpsQuaternionMatrix lpsResidueX lpsResidueY
    lpsEffectiveResidueX lpsEffectiveResidueY
  rw [splittingIndex_eq]

private theorem represents_iff {q : ℕ} [Fact q.Prime] {G : Type}
    (π : G → PGL(2, ZMod q)) (hπ : Function.Injective π) (t : LPSQuaternion)
    (v : G) (M : GL (Fin 2) (ZMod q)) (hM : M.val = lpsQuaternionMatrix q t)
    (hv : π v = Matrix.ProjGenLinGroup.mk M) (g : G) :
    represents q t (π g) ↔ g = v := by
  unfold represents
  rw [generatorMatrix_eq]
  constructor
  · rintro ⟨N, hN, hNg⟩
    have hNM : N = M := Units.ext (hN.trans hM.symm)
    apply hπ
    exact hNg.symm.trans ((congrArg Matrix.ProjGenLinGroup.mk hNM).trans hv.symm)
  · rintro rfl
    exact ⟨M, hM, hv.symm⟩

private theorem adjacency_eq {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : LabelledHecke.ProjectiveQuotient p G) :
    adjacency a.label = LabelledHecke.adjacency a := by
  apply LinearMap.ext
  intro f
  ext x
  exact (LabelledHecke.adjacency_apply a f x).symm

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
  let a : GeneralPSLAll.Parameters p := ⟨Fact.out, hp4, q, Fact.out, hq4, hχ⟩
  refine ⟨card_lpsQuaternionShell_eq_prime_add_one Fact.out hp4, GeneralPSLAll.label a,
    ?_, GeneralPSLAll.weighted_generates a, ?_⟩
  · intro t g
    exact represents_iff Matrix.ProjectiveSpecialLinearGroup.toPGL
      Matrix.ProjectiveSpecialLinearGroup.toPGL_injective t.val (GeneralPSLAll.label a t)
      (lpsQuaternionAwayGL q (GeneralPSLAll.awayGenerator a t)) rfl
      (GeneralPSLAll.toPGL_label a t) g
  · have hA : adjacency (GeneralPSLAll.label a) = GeneralPSLAll.weightedAdjacency a :=
      adjacency_eq (GeneralPSLAll.quotient a)
    rw [hA]
    exact GeneralPSLAll.weighted_spectrum a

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
  classical
  let a : GeneralPGL.Parameters p := ⟨Fact.out, hp4, q, Fact.out, hq4, hχ⟩
  refine ⟨card_lpsQuaternionShell_eq_prime_add_one Fact.out hp4, GeneralPGL.label a,
    ?_, GeneralPGL.weighted_generates a, ?_⟩
  · intro t g
    exact represents_iff id Function.injective_id t.val (GeneralPGL.label a t)
      (lpsQuaternionAwayGL q (GeneralPGL.awayGenerator a t)) rfl rfl g
  · have hA : adjacency (GeneralPGL.label a) = GeneralPGL.weightedAdjacency a :=
      adjacency_eq (GeneralPGL.quotient a)
    rw [hA]
    exact GeneralPGL.weighted_spectrum a

end LPS1988.Palomar
