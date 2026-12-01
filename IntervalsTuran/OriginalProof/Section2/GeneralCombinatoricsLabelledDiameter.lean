/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsLabelled

/-! # The diameter calculations for weighted graphs with given support -/
@[expose] public section
open scoped BigOperators MatrixGroups Classical
open Polynomial Polynomial.Chebyshev
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

private theorem exists_scaled_chebyshev (p l : ℕ) (hp : 1 < p) :
    ∃ Q : ℝ[X], Q.natDegree = l ∧ (∀ t : ℝ, |t| ≤ 2*Real.sqrt p → |Q.eval t| ≤ 1) ∧
      Q.eval (-((p:ℝ)+1)) = (-1:ℝ)^l * Q.eval ((p:ℝ)+1) ∧
      Real.sqrt p ^ l < 2*Q.eval ((p:ℝ)+1) := by
  let r := Real.sqrt (p:ℝ)
  have hp' : (1:ℝ)<p := by exact_mod_cast hp
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  let Q : ℝ[X] := (T ℝ l).comp (C ((2*r)⁻¹) * X)
  have hy : 0 < 2*r := by positivity
  refine ⟨Q,?_,?_,?_,?_⟩
  · simp only [Q, natDegree_comp, natDegree_T, Int.natAbs_natCast,
          natDegree_C_mul_X _ (inv_ne_zero hy.ne'), mul_one]
  · intro t ht
    have harg : |(2*r)⁻¹*t| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hy, ← div_eq_inv_mul, div_le_one hy]; exact ht
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X]
    rw [← Real.cos_arccos (abs_le.mp harg).1 (abs_le.mp harg).2, T_real_cos]
    exact Real.abs_cos_le_one _
  · simp only [Q,eval_comp,eval_mul,eval_C,eval_X,mul_neg,T_eval_neg,Int.cast_negOnePow_natCast]
  · have hparam : (2*r)⁻¹ * ((p:ℝ)+1) = Real.cosh (Real.log r) := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hr, ← hr2]; field_simp
    have hev : Q.eval ((p:ℝ)+1) = Real.cosh ((l:ℝ) * Real.log r) := by
      simp only [Q,eval_comp,eval_mul,eval_C,eval_X,hparam,T_real_cosh,Int.cast_natCast]
    rw [hev,Real.cosh_eq,Real.exp_nat_mul,Real.exp_log hr]
    change r ^ l < _
    linarith [Real.exp_pos (-((l:ℝ)*Real.log r))]

theorem support_diameter_nonbipartite (a : ProjectiveQuotient p G) (H : SimpleGraph G)
    (hm : ∀ u t, H.Adj u (u*a.label t) ∨ u=u*a.label t) (hsp : ControlledSpectrum a (fun _=>0)) :
    (H.diam : ℝ) ≤ 2*Real.log (Fintype.card G) / Real.log p + 2*Real.log 2 / Real.log p + 1 := by
  have hp := a.degreePrime.one_lt
  have hp' : (1:ℝ)<p := by exact_mod_cast hp
  have hn : 1 ≤ (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have hlp := Real.log_pos hp'
  have hln := Real.log_nonneg hn
  have hl2 := Real.log_nonneg (by norm_num : 1≤(2:ℝ))
  obtain ⟨u,v,hdist⟩ := H.exists_dist_eq_diam
  cases hd : H.diam with
  | zero => push_cast; positivity
  | succ l =>
    obtain ⟨Q,hdeg,hQ,_,hpow⟩ := exists_scaled_chebyshev p l hp
    have ht := kernel_test a H hm (fun _=>0) (by simp) (Or.inl fun _=>rfl)
      (by change (adjacency a) 0 = _ • 0; simp) hsp Q hQ u v (by omega)
    simp only [zero_mul,add_zero] at ht
    have hpow : (Real.sqrt p)^l ≤ 2 * Fintype.card G := by linarith
    have h := Real.log_le_log (pow_pos (Real.sqrt_pos.mpr (by linarith : 0 < (p:ℝ))) l) hpow
    rw [Real.log_pow, Real.log_sqrt (Nat.cast_nonneg _), Real.log_mul (by norm_num) (by linarith)] at h
    rw [Nat.cast_succ]
    apply (le_of_mul_le_mul_right (a := Real.log p) _ hlp)
    field_simp [hlp.ne']; nlinarith

theorem support_diameter_bipartite_strict (a : ProjectiveQuotient p G) (H : SimpleGraph G)
    (hm : ∀ u t, H.Adj u (u*a.label t) ∨ u=u*a.label t)
    (σ : G → ℝ) (hsum : ∑ x, σ x = 0) (hk : ∀ x, (σ x)^2 = 1)
    (hsig : adjacency a (WithLp.toLp 2 σ) = (-((p:ℝ)+1)) • (WithLp.toLp 2 σ))
    (hflip : ∀ u v, H.Adj u v → σ v = -σ u) (hsp : ControlledSpectrum a σ) :
    (H.diam : ℝ) < 2*Real.log (Fintype.card G) / Real.log p + 2 := by
  have hp := a.degreePrime.one_lt
  have hp' : (1:ℝ)<p := by exact_mod_cast hp
  have hn : 1 ≤ (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have hlp := Real.log_pos hp'
  have hln := Real.log_nonneg hn
  obtain ⟨u,v,hdist⟩ := H.exists_dist_eq_diam
  cases hd : H.diam with
  | zero => push_cast; positivity
  | succ m => cases m with
    | zero => push_cast; linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hln) hlp.le]
    | succ l =>
      have hδ : H.dist u v = l+2 := by omega
      have hreach : H.Reachable u v := by
        by_contra h; have he := H.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr h)
        omega
      obtain ⟨w,hw⟩ := hreach.exists_walk_length_eq_dist
      have parity {x y : G} (w : H.Walk x y) : σ y = (-1:ℝ)^w.length * σ x := by
        induction w with
        | nil => simp
        | cons h w ih => rw [ih, hflip _ _ h, SimpleGraph.Walk.length_cons, pow_succ]; ring
      have hpar : σ u * σ v = (-1:ℝ)^l := by
        have he := parity w
        rw [hw,hδ,pow_add] at he
        calc σ u * σ v = (-1:ℝ)^l * (σ u)^2 := by rw [he]; ring
             _ = _ := by rw [hk,mul_one]
      obtain ⟨Q,hdeg,hQ,hneg,hpow⟩ := exists_scaled_chebyshev p l hp
      have ht := kernel_test a H hm σ hsum (Or.inr hk) hsig hsp Q hQ u v (by omega)
      rw [hpar,hneg,←mul_assoc,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at ht
      have hh : Real.sqrt p ^ l < Fintype.card G := by linarith
      have hlog := Real.log_lt_log (pow_pos (Real.sqrt_pos.mpr (by linarith : 0<(p:ℝ))) l) hh
      rw [Real.log_pow,Real.log_sqrt (Nat.cast_nonneg _)] at hlog
      push_cast
      apply (lt_of_mul_lt_mul_right (a := Real.log p) _ hlp.le)
      field_simp [hlp.ne']; nlinarith
theorem support_diameter_bipartite (a : ProjectiveQuotient p G) (H : SimpleGraph G)
    (hm : ∀ u t, H.Adj u (u*a.label t) ∨ u=u*a.label t)
    (σ : G → ℝ) (hsum : ∑ x, σ x = 0) (hk : ∀ x, (σ x)^2 = 1)
    (hsig : adjacency a (WithLp.toLp 2 σ) = (-((p:ℝ)+1)) • (WithLp.toLp 2 σ))
    (hflip : ∀ u v, H.Adj u v → σ v = -σ u) (hsp : ControlledSpectrum a σ) :
    (H.diam : ℝ) ≤ 2*Real.log (Fintype.card G) / Real.log p + 2 :=
  (support_diameter_bipartite_strict a H hm σ hsum hk hsig hflip hsp).le

/-- A power of p in [n²,4n²] suffices for the original printed constant:
round the strict bipartite estimate using that the diameter is an integer. -/
theorem rounded_diameter {d n p m : ℕ} (hp : 1<p) (hn : 0<n)
    (hl : n^2 ≤ p^m) (hu : p^m ≤ (2*n)^2)
    (hd : (d:ℝ) < 2*Real.log n / Real.log p + 2) :
    (d:ℝ) ≤ 2*Real.log n / Real.log p + 2*Real.log 2 / Real.log p + 1 := by
  have hp' : (1:ℝ)<p := by exact_mod_cast hp
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hlog := Real.log_pos hp'
  have h₁ := Real.log_le_log (pow_pos hn' 2) (show (n:ℝ)^2 ≤ (p:ℝ)^m by exact_mod_cast hl)
  have h₂ := Real.log_le_log (pow_pos (by linarith : 0<(p:ℝ)) m)
    (show (p:ℝ)^m ≤ (2*n:ℝ)^2 by exact_mod_cast hu)
  rw [Real.log_pow,Real.log_pow] at h₁ h₂
  rw [Real.log_mul (by norm_num) hn'.ne'] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  have hlow : 2*Real.log n / Real.log p ≤ m := (div_le_iff₀ hlog).mpr h₁
  have hdm : (d:ℝ) < (m:ℝ)+2 := by linarith
  have hd' : d < m+2 := by exact_mod_cast hdm
  have hd'' : (d:ℝ) ≤ m+1 := by exact_mod_cast (show d ≤ m+1 by omega)
  have hup : (m:ℝ) ≤ (2*Real.log n + 2*Real.log 2) / Real.log p := by
    apply (le_div_iff₀ hlog).mpr; linarith
  rw [←add_div]
  linarith only [hd'',hup]

end IntervalsTuran.OriginalProof.Section2.LabelledHecke
