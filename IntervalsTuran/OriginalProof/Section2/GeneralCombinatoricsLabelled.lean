/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsDiameter
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumWeighted

/-! # Diameter tests for the support of a labelled adjacency
The proof permits both stationary steps and labels with the same endpoints. -/
@[expose] public section
noncomputable section
open scoped BigOperators MatrixGroups Classical
open Polynomial
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct IntervalsTuran.LPS1988
variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem support_kernel_zero (a : ProjectiveQuotient p G) (H : SimpleGraph G)
    (hm : ∀ u t, H.Adj u (u*a.label t) ∨ u=u*a.label t)
    (P : ℝ[X]) (u v : G) (hd : P.natDegree < H.dist u v) :
    (aeval (adjacency a) P (WithLp.toLp 2 (Pi.single v 1))) u = 0 := by
  let δ : EuclideanSpace ℝ G := WithLp.toLp 2 (Pi.single v 1)
  have hz (m : ℕ) (x) (hx : m < H.dist x v) : (((adjacency a)^m) δ) x = 0 := by
    induction m generalizing x with
    | zero =>
      have hne : x ≠ v := by rintro rfl; simp at hx
      simp [δ, hne]
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply,adjacency_apply]
      apply Finset.sum_eq_zero
      intro t _
      apply ih
      rcases hm x t with hadj | he
      · have hh := hadj.reachable.dist_triangle_left v
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hh
        omega
      · rw [←he]; omega
  let co : EuclideanSpace ℝ G →ₗ[ℝ] ℝ := (PiLp.proj 2 _ u).toLinearMap
  change co (aeval (adjacency a) P δ) = 0
  rw [aeval_eq_sum_range,LinearMap.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  change P.coeff m * (((adjacency a)^m) δ) u = 0
  rw [hz m u (by have h := Finset.mem_range.mp hm; omega),mul_zero]

theorem eigenvector_constant (a : ProjectiveQuotient p G)
    (hm : Module.finrank ℝ (Module.End.eigenspace (adjacency a) ((p:ℝ)+1)) = 1)
    (w : EuclideanSpace ℝ G) (hw : adjacency a w = ((p:ℝ)+1) • w) :
    ∃ c : ℝ, ∀ x, w x = c := by
  let E := Module.End.eigenspace (adjacency a) ((p:ℝ)+1)
  let e : EuclideanSpace ℝ G := WithLp.toLp 2 (fun _ => 1)
  have he : e ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext x
    rw [adjacency_apply]
    change (∑ _t : LPSGeneratorIndex p, (1:ℝ)) = ((p:ℝ)+1)*1
    simp [generator_card a]
  let z : E := ⟨e,he⟩
  have hn : z ≠ 0 := by
    intro h; have hd := congrArg (fun v : E => (v.1 : EuclideanSpace ℝ G) 1) h
    exact one_ne_zero hd
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' z hn).mp hm
    (⟨w,Module.End.mem_eigenspace_iff.mpr hw⟩ : E)
  refine ⟨c, fun x => ?_⟩
  have ht := (congrArg (fun v : E => (v.1 : EuclideanSpace ℝ G) x) hc).symm
  change w x = c * 1 at ht
  simpa only [mul_one] using ht

/-- Each eigenfunction either has an eigenvalue in the Ramanujan interval,
is a constant function, or is a multiple of the specified sign function.
On the nonbipartite branch the sign is the zero function. -/
def ControlledSpectrum (a : ProjectiveQuotient p G) (σ : G → ℝ) : Prop :=
  ∀ μ (w : EuclideanSpace ℝ G), w ≠ 0 → adjacency a w = μ • w →
    |μ| ≤ 2*Real.sqrt p ∨ (∃ c : ℝ, ∀ x, w x = c) ∨ (∃ c : ℝ, ∀ x, w x = c*σ x)

theorem kernel_test (a : ProjectiveQuotient p G) (H : SimpleGraph G)
    (hm : ∀ u t, H.Adj u (u*a.label t) ∨ u=u*a.label t)
    (σ : G → ℝ) (hsum : ∑ x, σ x = 0) (hk : (∀ x, σ x = 0) ∨ ∀ x, (σ x)^2 = 1)
    (hsig : adjacency a (WithLp.toLp 2 σ) = (-((p:ℝ)+1)) • (WithLp.toLp 2 σ))
    (hspec : ControlledSpectrum a σ)
    (P : ℝ[X]) (hP : ∀ μ : ℝ, |μ| ≤ 2*Real.sqrt p → |P.eval μ| ≤ 1)
    (u v : G) (hd : P.natDegree < H.dist u v) :
    P.eval ((p:ℝ)+1) + σ u * σ v * P.eval (-((p:ℝ)+1)) ≤ Fintype.card G := by
  let n : ℝ := Fintype.card G
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  let δ : EuclideanSpace ℝ G := WithLp.toLp 2 (Pi.single v 1)
  let e : EuclideanSpace ℝ G := WithLp.toLp 2 (fun _ => 1)
  let t : EuclideanSpace ℝ G := WithLp.toLp 2 σ
  let b : EuclideanSpace ℝ G := e + σ v • t
  have hbval (x) : b x = 1 + σ v * σ x := rfl
  have hsumB : (∑ x, b x) = n := by
    simp only [hbval, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.mul_sum, hsum, mul_zero, add_zero, mul_one]; rfl
  have hsumSB : (∑ x, σ x * b x) = n * σ v := by
    rcases hk with hz | hs
    · simp [hz]
    · calc
        _ = ∑ x, (σ x + σ v) := by
          apply Finset.sum_congr rfl
          intro x _; rw [hbval]; nlinarith [congrArg (fun z : ℝ => σ v * z) (hs x)]
        _ = _ := by simp only [Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const,
                            Finset.card_univ, nsmul_eq_mul]; rfl
  have hsumBB : (∑ x, (b x)^2) = n * (b v) := by
    calc
      _ = ∑ x, (b x + σ v * (σ x * b x)) := by
        apply Finset.sum_congr rfl
        intro x _; rw [hbval]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumB, hsumSB,hbval]; ring
  have hdtest (f : G → ℝ) : ∑ x, f x * δ x = f v := by
    simp [δ, Pi.single_apply, mul_ite]
  have hdelta : δ v = 1 := by simp [δ]
  have hδ : (∑ x, δ x) = 1 := by simp [δ]
  let z := δ - n⁻¹ • b
  have hzval (x : G) : z x = δ x - n⁻¹*b x := rfl
  have hz0 : (∑ x, z x) = 0 := by
    simp only [hzval, Finset.sum_sub_distrib, ← Finset.mul_sum, hδ, hsumB, inv_mul_cancel₀ hn.ne', sub_self]
  have hzσ : ∑ x, σ x * z x = 0 := by
    simp only [hzval, mul_sub, Finset.sum_sub_distrib, hdtest,
      show ∀ x, σ x * (n⁻¹ * b x) = n⁻¹ * (σ x * b x) by intro x; ring,
      ← Finset.mul_sum, hsumSB]
    rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul, sub_self]
  have hzNorm : ‖z‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    have hpoint (x : G) : (z x)^2 = δ x * δ x - (2*n⁻¹) * (b x * δ x) + n⁻¹^2 * (b x)^2 := by
      rw [hzval]; ring
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdtest,
      hdelta, hsumBB]
    have hr : n⁻¹^2 * (n*b v) = n⁻¹ * b v := by field_simp [hn.ne']
    rw [hr,hbval]
    nlinarith [mul_nonneg (inv_nonneg.mpr hn.le) (sq_nonneg (σ v)), inv_nonneg.mpr hn.le]
  let A := adjacency a
  let hs := adjacency_symmetric a
  have hcontract : ‖aeval A P z‖ ≤ ‖z‖ := by
    apply norm_aeval_le_of_spectral_support A hs P z
    intro i
    let B := hs.eigenvectorBasis rfl
    let w := B i
    obtain hμ | ⟨c,hc⟩ | ⟨c,hc⟩ := hspec (hs.eigenvalues rfl i) w
      (hs.hasEigenvector_eigenvectorBasis rfl i).2 (hs.apply_eigenvectorBasis rfl i)
    · exact Or.inl (hP _ hμ)
    all_goals right; change B.repr z i = 0; rw [B.repr_apply_apply]
    all_goals change inner ℝ w z = 0; simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    · simp only [hc,←Finset.sum_mul,hz0,zero_mul]
    · calc
        _ = ∑ x, c * (σ x * z x) := by apply Finset.sum_congr rfl; intro x _; rw [hc]; ring
        _ = _ := by rw [←Finset.mul_sum,hzσ,mul_zero]
  have he : A e = ((p:ℝ)+1) • e := by
    ext x
    rw [show A=adjacency a from rfl,adjacency_apply]
    change (∑ _t : LPSGeneratorIndex p, (1:ℝ)) = ((p:ℝ)+1)*1
    simp [generator_card a]
  have hcoord : -(aeval A P z) u ≤ 1 := calc
    _ ≤ |(aeval A P z) u| := neg_le_abs _
    _ ≤ ‖aeval A P z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (aeval A P z) u
    _ ≤ ‖z‖ := hcontract
    _ ≤ 1 := hzNorm
  change -((aeval A P) (δ - n⁻¹ • (e + σ v • t))) u ≤ 1 at hcoord
  have ht : A t = -((p:ℝ)+1) • t := hsig
  rw [map_sub, map_smul, map_add, map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul (p := P) he,
    Module.End.aeval_apply_of_mem_apply_eq_smul (p := P) ht] at hcoord
  change -((aeval (adjacency a) P δ) u - n⁻¹ *
    (P.eval ((p:ℝ)+1) * 1 + σ v * (P.eval (-((p:ℝ)+1)) * σ u))) ≤ 1 at hcoord
  rw [support_kernel_zero a H hm P u v hd, zero_sub, neg_neg, mul_one] at hcoord
  have hr := (div_le_iff₀ hn).mp (show (P.eval ((p:ℝ)+1) +
    σ v * (P.eval (-((p:ℝ)+1)) * σ u)) / n ≤ 1 by simpa [div_eq_inv_mul] using hcoord)
  change _ ≤ n
  linarith only [hr, show σ v * (P.eval (-((p:ℝ)+1)) * σ u) = σ u * σ v * P.eval (-((p:ℝ)+1)) by ring]
end IntervalsTuran.OriginalProof.Section2.LabelledHecke
