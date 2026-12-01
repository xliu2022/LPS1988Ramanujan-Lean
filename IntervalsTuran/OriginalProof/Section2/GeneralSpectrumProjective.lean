module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumQuotients
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumGap

/-! LPS Theorem 4.1, reduced to the representation estimate (1.5), for both
actual projective groups, including the multiplicities at the spectral endpoints. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators Classical
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct

namespace GeneralPSLAll
variable {p : ℕ}

theorem weighted_spectrum_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    (∀ μ : ℝ, Module.End.HasEigenvalue (weightedAdjacency a) μ → μ ≠ (p:ℝ)+1 →
      |μ| ≤ 2*Real.sqrt p) ∧
    Module.finrank ℝ (Module.End.eigenspace (weightedAdjacency a) ((p:ℝ)+1)) = 1 :=
  LabelledHecke.residue_spectrum (quotient a) hb (weighted_group_order a)

theorem weighted_generates_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    Subgroup.closure (Set.range (label a)) = ⊤ :=
  LabelledHecke.closure_eq_top_of_multiplicity_one (quotient a)
    (weighted_spectrum_of_representation a hb).2

end GeneralPSLAll

namespace GeneralPGL
variable {p : ℕ}

theorem weighted_spectrum_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    (∀ μ : ℝ, Module.End.HasEigenvalue (weightedAdjacency a) μ → μ ≠ (p:ℝ)+1 →
      μ ≠ -((p:ℝ)+1) → |μ| ≤ 2*Real.sqrt p) ∧
    Module.finrank ℝ (Module.End.eigenspace (weightedAdjacency a) ((p:ℝ)+1)) = 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (weightedAdjacency a) (-((p:ℝ)+1))) = 1 :=
  LabelledHecke.nonresidue_spectrum (quotient a) hb (weighted_group_order a) (characterReal a) (characterReal_label a)

theorem weighted_generates_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    Subgroup.closure (Set.range (label a)) = ⊤ :=
  LabelledHecke.closure_eq_top_of_multiplicity_one (quotient a)
    (weighted_spectrum_of_representation a hb).2.1

theorem negative_eigenfunction_of_multiplicity_one (a : Parameters p)
    (hm : Module.finrank ℝ (Module.End.eigenspace (weightedAdjacency a) (-((p:ℝ)+1))) = 1)
    (f : PGL(2,ZMod a.q) → ℝ)
    (he : ∀ x, (∑ t : LPSGeneratorIndex p, f (x*label a t)) = -((p:ℝ)+1)*f x) :
    ∃ c : ℝ, ∀ x, f x = c * characterReal a x := by
  let E := Module.End.eigenspace (weightedAdjacency a) (-((p:ℝ)+1))
  have memE (g : PGL(2,ZMod a.q) → ℝ)
      (hg : ∀ x, (∑ t : LPSGeneratorIndex p, g (x*label a t)) = -((p:ℝ)+1)*g x) :
      WithLp.toLp 2 g ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext x
    rw [LabelledHecke.adjacency_apply]
    exact hg x
  let v : E := ⟨WithLp.toLp 2 (characterReal a),memE _ (by
    intro x
    simp only [map_mul,characterReal_label,Finset.sum_const,Finset.card_univ,
      LabelledHecke.generator_card (quotient a),nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring)⟩
  let w : E := ⟨WithLp.toLp 2 f,memE _ he⟩
  have hn : v ≠ 0 := by
    intro h
    have hv := congrArg (fun z : E => (z.1 : EuclideanSpace ℝ _) 1) h
    change characterReal a 1 = 0 at hv
    simpa using hv
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v hn).mp hm w
  exact ⟨c,fun x => (congrArg (fun z : E => (z.1 : EuclideanSpace ℝ _) x) hc).symm⟩

end GeneralPGL

end IntervalsTuran.OriginalProof.Section2
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.weighted_spectrum_of_representation
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.weighted_spectrum_of_representation
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.negative_eigenfunction_of_multiplicity_one
