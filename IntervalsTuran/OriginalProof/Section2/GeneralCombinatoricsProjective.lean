/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsBipartiteDiameter
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsCayley
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumProjective
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLGraph

/-! # Section 5 on the simple projective graphs
When the labels are distinct, the weighted and simple adjacencies coincide.
The hypothesis `2*p < q^2` suffices on both branches. -/
@[expose] public section
noncomputable section
open scoped BigOperators MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct

namespace GeneralPGL
variable {p : ℕ}

theorem generatorSet_eq_range (a : Parameters p) :
    ((cayley a).generators : Set (cayley a).Vertex) = Set.range (label a) := by
  change ((Finset.univ.image (label a)) : Set PGL(2,ZMod a.q)) = Set.range (label a)
  simp

theorem cayley_bipartiteSign (a : Parameters p) : (cayley a).HasBipartiteSign := by
  refine ⟨characterReal a, fun x => ?_, fun x s hs => ?_⟩
  · change ((determinantCharacter a.q x : ℤ) : ℝ) = 1 ∨ ((determinantCharacter a.q x : ℤ) : ℝ) = -1
    exact_mod_cast sq_eq_one_iff.mp (determinantCharacter_sq a.q x)
  · obtain ⟨i,rfl⟩ := (show s ∈ Set.range (label a) by rw [← generatorSet_eq_range]; exact hs)
    have h (v : PGL(2,ZMod a.q)) : characterReal a (v * label a i) = -characterReal a v := by
      rw [map_mul, characterReal_label, mul_neg_one]
    exact h x

theorem simpleAdjacency_eq_sum (a : Parameters p) (hsize : 2*p < a.q^2)
    (f : PGL(2,ZMod a.q) → ℝ) (x : PGL(2,ZMod a.q)) :
    (cayley a).adjacency f x = ∑ t : LPSGeneratorIndex p, f (x * label a t) := by
  change (∑ s ∈ Finset.univ.image (label a), f (x*s)) = _
  exact Finset.sum_image (fun t _ u _ h => label_injective a hsize h)

theorem simple_spectrum_of_representation (a : Parameters p) (hsize : 2*p < a.q^2)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    (cayley a).HasNontrivialEigenvalueBound (2*Real.sqrt p) := by
  intro μ f hf hpos hneg he
  have hval : ((cayley a).valency : ℝ) = (p:ℝ)+1 := by exact_mod_cast cayley_valency a hsize
  rw [hval] at hpos hneg
  apply (weighted_spectrum_of_representation a hb).1 μ _ hpos hneg
  apply weighted_eigenvalue a f hf
  intro x
  exact (simpleAdjacency_eq_sum a hsize f x).symm.trans (congrFun he x)

theorem diameter_of_representation (a : Parameters p) (hsize : 2*p < a.q^2)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    ((simpleGraph a).diam : ℝ) ≤ 2 * Real.log ((cayley a).order : ℝ) / Real.log p + 2 := by
  apply LPS1988.bipartite_diameter_bound (cayley a) a.degreePrime.one_lt (cayley_valency a hsize)
    (simple_spectrum_of_representation a hsize hb) _ (cayley_bipartiteSign a)
  rw [generatorSet_eq_range]
  exact weighted_generates_of_representation a hb

end GeneralPGL

namespace GeneralPSLAll
variable {p : ℕ}

private theorem generators_image (a : Parameters p) (hsize : 2*p < a.q^2) :
    generators a = Finset.univ.image (label a) := by
  apply Finset.erase_eq_of_notMem
  simp [label_ne_one a (by omega : p < 4*a.q^2)]

theorem simpleAdjacency_eq_sum (a : Parameters p) (hsize : 2*p < a.q^2)
    (f : PSL(2,ZMod a.q) → ℝ) (x : PSL(2,ZMod a.q)) :
    (cayley a).adjacency f x = ∑ t : LPSGeneratorIndex p, f (x * label a t) := by
  change (∑ s ∈ generators a, f (x*s)) = _
  rw [generators_image a hsize]
  exact Finset.sum_image (fun t _ u _ h => label_injective a hsize h)

theorem simple_zeroSumBound_of_representation (a : Parameters p) (hsize : 2*p < a.q^2)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    (cayley a).HasZeroSumBound (2*Real.sqrt p) := by
  apply (cayley a).hasZeroSumBound_of_eigenvalueBound (by positivity)
  intro μ f hsum hf he
  have hgen : Subgroup.closure ((cayley a).generators : Set (cayley a).Vertex) = ⊤ := by
    have hs : ((cayley a).generators : Set (cayley a).Vertex) = Set.range (label a) := by
      change ((generators a) : Set PSL(2,ZMod a.q)) = Set.range (label a)
      rw [generators_image a hsize]
      simp
    rw [hs]
    exact weighted_generates_of_representation a hb
  apply (weighted_spectrum_of_representation a hb).1 μ
  · apply weighted_eigenvalue a f hf
    intro x
    exact (simpleAdjacency_eq_sum a hsize f x).symm.trans (congrFun he x)
  · intro hμ
    have hval : ((cayley a).valency : ℝ) = (p:ℝ)+1 := by exact_mod_cast cayley_valency a hsize
    rw [← hval] at hμ
    rw [hμ] at he
    exact hf ((cayley a).zero_of_zeroSum_valency_eigenvector hgen f hsum he)

theorem sectionFive_of_representation (a : Parameters p) (hsize : 2*p < a.q^2)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    ((simpleGraph a).diam : ℝ) ≤ 2 * Real.log ((cayley a).order : ℝ) / Real.log p +
      2 * Real.log 2 / Real.log p + 1 ∧
    ((simpleGraph a).indepNum : ℝ) ≤ 2 * Real.sqrt p / (p+1) * Fintype.card PSL(2,ZMod a.q) ∧
    ((p : ℝ)+1) / (2 * Real.sqrt p) ≤ (simpleGraph a).chromaticNumber.toNat := by
  have hs := simple_zeroSumBound_of_representation a hsize hb
  refine ⟨LPS1988.diameter_of_zeroSum_ramanujan (cayley a) a.degreePrime.one_lt (cayley_valency a hsize) hs,?_⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast a.degreePrime.pos
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_succ] using
    LPS1988.independent_and_chromatic_bounds (simpleGraph a) (Nat.zero_lt_succ p)
      (simpleGraph_isRegular a hsize) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hp))
      ((cayley a).simpleGraph_zeroSumAdjacencyBound hs)

end GeneralPSLAll
end IntervalsTuran.OriginalProof.Section2
