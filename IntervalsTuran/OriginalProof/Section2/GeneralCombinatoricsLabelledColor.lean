/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsLabelled
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatorics

/-! # Independent sets and proper colorings for all labelled residue graphs
An independent set contains neither endpoint pair of any labelled step, even
when that step is a loop. A proper coloring separates the endpoints of each step.
The resulting inequalities apply without an injectivity or size condition. -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical MatrixGroups
open Polynomial
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct IntervalsTuran.LPS1988
variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem norm_adjacency_of_controlled (a : ProjectiveQuotient p G)
    (hsp : ControlledSpectrum a (fun _=>0)) (f : EuclideanSpace ℝ G) (hf : ∑ x, f x = 0) :
    ‖adjacency a f‖ ≤ (2*Real.sqrt p) * ‖f‖ := by
  let θ : ℝ := 2*Real.sqrt p
  have hp : (0:ℝ)<p := by exact_mod_cast a.degreePrime.pos
  have hθ : 0<θ := by dsimp [θ]; positivity
  let A := adjacency a
  let hs := adjacency_symmetric a
  let P : ℝ[X] := C θ⁻¹ * X
  have hcontract : ‖aeval A P f‖ ≤ ‖f‖ := by
    apply norm_aeval_le_of_spectral_support A hs P f
    intro i
    let B := hs.eigenvectorBasis rfl
    let w := B i
    obtain hμ | ⟨c,hc⟩ | ⟨c,hc⟩ := hsp (hs.eigenvalues rfl i) w
      (hs.hasEigenvector_eigenvectorBasis rfl i).2 (hs.apply_eigenvectorBasis rfl i)
    · left
      change |(C θ⁻¹ * X).eval (hs.eigenvalues rfl i)| ≤ 1
      rw [eval_mul,eval_C,eval_X,abs_mul,abs_inv,abs_of_pos hθ,←div_eq_inv_mul,div_le_one hθ]
      exact hμ
    · right
      change B.repr f i = 0
      rw [B.repr_apply_apply]
      change inner ℝ w f = 0
      simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial,hc,←Finset.sum_mul,hf,zero_mul]
    · exfalso
      apply (hs.hasEigenvector_eigenvectorBasis rfl i).2
      ext x
      change w x = 0
      simpa only [mul_zero] using hc x
  change ‖aeval A (C θ⁻¹ * X) f‖ ≤ ‖f‖ at hcontract
  rw [map_mul, Module.End.mul_apply,aeval_C,Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply,Module.End.one_apply,aeval_X,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hθ,← div_eq_inv_mul] at hcontract
  have hh := (div_le_iff₀ hθ).mp hcontract
  rw [mul_comm ‖f‖ θ] at hh
  exact hh

theorem labelled_independent_card (a : ProjectiveQuotient p G) (hsp : ControlledSpectrum a (fun _=>0))
    (s : Finset G) (hs : ∀ x ∈ s, ∀ i, x*a.label i ∉ s) :
    (s.card : ℝ) * ((p:ℝ)+1) ≤ (2*Real.sqrt p) * Fintype.card G := by
  let op := fun (f : G → ℝ) (x : G) => ∑ i:LPSGeneratorIndex p, f (x*a.label i)
  have hb (f : G → ℝ) (hf : (∑ x, f x)=0) :
      Real.sqrt (∑ x, (op f x)^2) ≤ (2*Real.sqrt p) * Real.sqrt (∑ x, (f x)^2) := by
    have h := norm_adjacency_of_controlled a hsp (WithLp.toLp 2 f) hf
    convert h using 1
    · rw [EuclideanSpace.norm_eq]
      simp [op,adjacency_apply,Real.norm_eq_abs]
    · rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs]
  have hr := card_mul_degree_le_of_operator (p+1) (by positivity : (0:ℝ)≤2*Real.sqrt p) op hb s (by
    intro x hx
    change (∑ i:LPSGeneratorIndex p, if x*a.label i ∈ s then _ else _) = _
    simp only [if_neg (hs x hx _), Finset.sum_const,Finset.card_univ,generator_card a,nsmul_eq_mul])
  simpa only [Nat.cast_succ] using hr

theorem labelled_coloring_bound (a : ProjectiveQuotient p G) (hsp : ControlledSpectrum a (fun _=>0))
    {m : ℕ} (c : G → Fin m) (hc : ∀ x i, c x ≠ c (x*a.label i)) :
    ((p:ℝ)+1) / (2*Real.sqrt p) ≤ m := by
  let F (j : Fin m) := Finset.univ.filter (fun x => c x = j)
  have hsum : Fintype.card G = ∑ j, (F j).card := by
    exact Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := c) (fun _ _ => Finset.mem_univ _)
  have hclass (j : Fin m) := labelled_independent_card a hsp (F j) (by
    intro x hx i hy
    exact hc x i ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hclass j)
  rw [←Finset.sum_mul,←Nat.cast_sum,←hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hle
  have hn : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hp : (0:ℝ)<p := by exact_mod_cast a.degreePrime.pos
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ hn).mp
  linarith only [hle, mul_comm ((p:ℝ)+1) (Fintype.card G:ℝ),
    show (m:ℝ)*(2*Real.sqrt p * Fintype.card G) = (m*(2*Real.sqrt p)) * Fintype.card G by ring]

end IntervalsTuran.OriginalProof.Section2.LabelledHecke
