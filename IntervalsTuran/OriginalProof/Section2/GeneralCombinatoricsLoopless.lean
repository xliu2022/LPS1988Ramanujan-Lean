/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsLabelledColor
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsAllModuli

/-! # The usual independence and chromatic numbers whenever the labels have no loops
Parallel edges have no effect on these two invariants. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

theorem independent_and_chromatic_of_loopless (a : Parameters p)
    (hloop : ∀ t, label a t ≠ 1) (hb : LabelledHecke.RepresentationEstimate p a.q) :
    ((simpleGraph a).indepNum:ℝ) ≤ 2*Real.sqrt p / (p+1) * Fintype.card PSL(2,ZMod a.q) ∧
    ((p:ℝ)+1)/(2*Real.sqrt p) ≤ (simpleGraph a).chromaticNumber.toNat := by
  have he (x : PSL(2,ZMod a.q)) (t : LPSGeneratorIndex p) : (simpleGraph a).Adj x (x*label a t) := by
    rw [simpleGraph_adj_iff_exists_generator,inv_mul_cancel_left]
    exact ⟨hloop t,t,rfl⟩
  have hs := controlled_of_representation a hb
  constructor
  · obtain ⟨s,hs'⟩ := (simpleGraph a).exists_isNIndepSet_indepNum
    have h := LabelledHecke.labelled_independent_card (quotient a) hs s (by
      intro x hx t hy; exact hs'.isIndepSet hx hy (he x t).ne (he x t))
    rw [hs'.card_eq] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; exact h
  · obtain ⟨c⟩ := (simpleGraph a).colorable_chromaticNumber_of_fintype
    exact LabelledHecke.labelled_coloring_bound (quotient a) hs c (fun x t => c.valid (he x t))
end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
