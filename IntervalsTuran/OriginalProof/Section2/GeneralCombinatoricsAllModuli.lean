/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsLabelledDiameter
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsProjective

/-! # Section 5 diameter estimates on both LPS supports, at all moduli -/
@[expose] public section
noncomputable section
open scoped BigOperators MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct

namespace GeneralPSLAll
variable {p : ℕ}

theorem controlled_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    LabelledHecke.ControlledSpectrum (quotient a) (fun _=>0) := by
  intro μ w hn hw
  obtain ⟨hbound,hdim⟩ := weighted_spectrum_of_representation a hb
  by_cases h : μ = (p:ℝ)+1
  · exact Or.inr (Or.inl (LabelledHecke.eigenvector_constant (quotient a) hdim w (h ▸ hw)))
  · exact Or.inl (hbound μ (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hw,hn⟩) h)

theorem support_diameter_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    ((simpleGraph a).diam : ℝ) ≤ 2*Real.log (Fintype.card PSL(2,ZMod a.q)) / Real.log p +
      2*Real.log 2 / Real.log p + 1 := by
  apply LabelledHecke.support_diameter_nonbipartite (quotient a) (simpleGraph a)
  · intro x t
    change (simpleGraph a).Adj x (x*label a t) ∨ x=x*label a t
    by_cases h : label a t = 1
    · exact Or.inr (by rw [h,mul_one])
    · left; rw [simpleGraph_adj_iff_exists_generator,inv_mul_cancel_left]
      exact ⟨h,t,rfl⟩
  · exact controlled_of_representation a hb

end GeneralPSLAll

namespace GeneralPGL
variable {p : ℕ}

theorem support_diameter_strict_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    ((simpleGraph a).diam : ℝ) < 2*Real.log (Fintype.card PGL(2,ZMod a.q)) / Real.log p + 2 := by
  let σ := characterReal a
  have hflip (x : PGL(2,ZMod a.q)) (t : LPSGeneratorIndex p) : σ (x*label a t) = -σ x := by
    rw [map_mul]; simp [σ]
  apply LabelledHecke.support_diameter_bipartite_strict (quotient a) (simpleGraph a) _ σ
  · have hpos : 0 < Fintype.card (LPSGeneratorIndex p) := by rw [LabelledHecke.generator_card (quotient a)]; omega
    let t := Classical.choice (Fintype.card_pos_iff.mp hpos)
    have h := Equiv.sum_comp (Equiv.mulRight (label a t)) (fun x => σ x)
    simp only [Equiv.coe_mulRight,hflip,Finset.sum_neg_distrib] at h
    linarith
  · intro x
    change (((determinantCharacter a.q x : ℤ) : ℝ))^2 = 1
    exact_mod_cast determinantCharacter_sq a.q x
  · ext x
    rw [LabelledHecke.adjacency_apply]
    change (∑ t : LPSGeneratorIndex p, σ (x*label a t)) = -((p:ℝ)+1)*σ x
    simp only [hflip,Finset.sum_const,Finset.card_univ,LabelledHecke.generator_card (quotient a),
      nsmul_eq_mul,Nat.cast_succ]; ring
  · intro x y hxy
    obtain ⟨t,ht⟩ := (simpleGraph_adj_iff_exists_generator a x y).mp hxy
    have he : x*label a t = y := by rw [ht,mul_inv_cancel_left]
    exact he ▸ hflip x t
  · intro μ w hn hw
    obtain ⟨hbound,hpos,hneg⟩ := weighted_spectrum_of_representation a hb
    by_cases hp : μ=(p:ℝ)+1
    · exact Or.inr (Or.inl (LabelledHecke.eigenvector_constant (quotient a) hpos w (hp ▸ hw)))
    by_cases hm : μ= -((p:ℝ)+1)
    · right; right
      apply negative_eigenfunction_of_multiplicity_one a hneg w
      intro x
      have hh := congrArg (fun f : EuclideanSpace ℝ PGL(2,ZMod a.q) => f x) hw
      change LabelledHecke.adjacency (quotient a) w x = μ * w x at hh
      rw [LabelledHecke.adjacency_apply,hm] at hh
      exact hh
    · exact Or.inl (hbound μ (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr hw, hn⟩) hp hm)
  · intro x t
    left
    change (simpleGraph a).Adj x (x*label a t)
    rw [simpleGraph_adj_iff_exists_generator,inv_mul_cancel_left]
    exact ⟨t,rfl⟩
theorem support_diameter_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    ((simpleGraph a).diam : ℝ) ≤ 2*Real.log (Fintype.card PGL(2,ZMod a.q)) / Real.log p + 2 :=
  (support_diameter_strict_of_representation a hb).le
end GeneralPGL
end IntervalsTuran.OriginalProof.Section2
