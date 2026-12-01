/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module

public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Integral arithmetic in the bipartite case of LPS Theorem 3.4

If the norm is a power of a nonsquare modulo q but the three imaginary coordinates
vanish modulo q, the exponent is even. Factoring the norm minus the square of
the real coordinate over the integers gives the sharper fourth-power estimate.
-/
@[expose] public section
set_option autoImplicit false
namespace IntervalsTuran.OriginalProof.Section2.GeneralPGL

/-- An odd power of a nonsquare cannot be a square in a field. -/
theorem even_of_pow_eq_sq_of_nonsquare {F : Type*} [Field F] {x y : F} {n : ℕ}
    (hns : ¬ IsSquare x) (h : x ^ n = y ^ 2) : Even n := by
  rcases Nat.even_or_odd n with he | ⟨r, hr⟩
  · exact he
  · exfalso
    have hx : x ≠ 0 := by intro hx; exact hns (by rw [hx]; exact ⟨0, by simp⟩)
    have hxr : x ^ r ≠ 0 := pow_ne_zero _ hx
    have he : (x ^ r) ^ 2 * x = y ^ 2 := by
      rw [hr, pow_add, pow_one, pow_mul'] at h
      exact h
    apply hns
    refine ⟨y / x ^ r, ?_⟩
    field_simp
    linear_combination he

/-- The two factors of a difference of squares cannot share q when q ∤ 2m. -/
theorem prime_square_dvd_factor {q m z : ℤ} (hq : Prime q) (hunit : ¬ q ∣ 2 * m)
    (h : q ^ 2 ∣ m ^ 2 - z ^ 2) : q ^ 2 ∣ m - z ∨ q ^ 2 ∣ m + z := by
  have hf : q ^ 2 ∣ (m - z) * (m + z) := by
    rwa [show (m-z)*(m+z) = m^2-z^2 by ring]
  by_cases hd : q ∣ m - z
  · left
    apply hq.pow_dvd_of_dvd_mul_right 2 _ hf
    intro he
    apply hunit
    convert dvd_add hd he using 1
    ring
  · exact Or.inr (hq.pow_dvd_of_dvd_mul_left 2 hd hf)

/-- A nontrivial three-square remainder forces the fourth-power lower bound. -/
theorem four_mul_pow_bound_of_even {p q n : ℕ} [Fact q.Prime] (hp : 0 < p) (hq : 2 < q)
    (hpq : (p : ZMod q) ≠ 0) (heven : Even n)
    {z b c d : ℤ} (hnontriv : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (hnorm : (p : ℤ)^n = z^2 + (q : ℤ)^2 * (b^2 + c^2 + d^2)) :
    q^4 ≤ 4 * p^n := by
  obtain ⟨r, hr⟩ := heven
  let m : ℤ := (p : ℤ) ^ r
  have hm : 0 < m := pow_pos (by exact_mod_cast hp) _
  have hpow : (p : ℤ)^n = m^2 := by rw [hr, pow_add]; ring
  have hs : 0 < b^2 + c^2 + d^2 := by
    rcases hnontriv with hb | hc | hd
    · linarith [sq_pos_of_ne_zero hb, sq_nonneg c, sq_nonneg d]
    · linarith [sq_pos_of_ne_zero hc, sq_nonneg b, sq_nonneg d]
    · linarith [sq_pos_of_ne_zero hd, sq_nonneg b, sq_nonneg c]
  have hqz : 0 < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  have hdiff : 0 < m^2 - z^2 := by
    have hs' := mul_pos (sq_pos_of_pos hqz) hs
    linarith only [hnorm, hpow, hs']
  have hz : |z| < m := (sq_lt_sq₀ (abs_nonneg z) hm.le).mp (by
    rw [sq_abs]; omega)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hz
  have hunit : ¬ (q : ℤ) ∣ 2 * m := by
    intro hd
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*m) q).mpr hd
    have htwo : (2 : ZMod q) ≠ 0 := by
      change ((2 : ℕ) : ZMod q) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hq
    have hm' : (m : ZMod q) ≠ 0 := by simpa [m] using pow_ne_zero r hpq
    exact mul_ne_zero htwo hm' (by simpa using he)
  have hprime : Prime (q : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : q.Prime))
  have hdiv : (q : ℤ)^2 ∣ m^2 - z^2 :=
    ⟨b^2 + c^2 + d^2, by linarith only [hnorm,hpow]⟩
  have hle : (q : ℤ)^2 ≤ 2*m := by
    rcases prime_square_dvd_factor hprime hunit hdiv with hd | hd
    · have := Int.le_of_dvd (by omega : 0 < m-z) hd
      omega
    · have := Int.le_of_dvd (by omega : 0 < m+z) hd
      omega
  have hsq := (sq_le_sq₀ (sq_nonneg (q : ℤ)) (by omega : 0 ≤ 2*m)).mpr hle
  have hz' : (q : ℤ)^4 ≤ 4*(p : ℤ)^n := by
    rw [hpow]
    nlinarith only [hsq]
  exact_mod_cast hz'

/-- In the nonsquare branch every lift of scalar projective reduction has even length. -/
theorem four_mul_pow_bound {p q n : ℕ} [Fact q.Prime] (hp : 0 < p) (hq : 2 < q)
    (hpq : (p : ZMod q) ≠ 0) (hns : ¬ IsSquare (p : ZMod q))
    {z b c d : ℤ} (hnontriv : b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (hnorm : (p : ℤ)^n = z^2 + (q : ℤ)^2 * (b^2 + c^2 + d^2)) :
    q^4 ≤ 4 * p^n := by
  have hcast := congrArg (fun x : ℤ => (x : ZMod q)) hnorm
  have hmod : (p : ZMod q)^n = (z : ZMod q)^2 := by simpa using hcast
  exact four_mul_pow_bound_of_even hp hq hpq (even_of_pow_eq_sq_of_nonsquare hns hmod)
    hnontriv hnorm

theorem log_bound_of_four_mul_pow {p q n : ℕ} (hp : 1 < p) (hq : 0 < q)
    (h : q^4 ≤ 4 * p^n) :
    (4 * Real.log (q : ℝ) - Real.log 4) / Real.log (p : ℝ) ≤ n := by
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (q : ℝ)^4 ≤ 4*(p : ℝ)^n := by exact_mod_cast h
  have hlog := Real.log_le_log (pow_pos hqr _) h'
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by linarith : (p : ℝ) ≠ 0)),
    Real.log_pow, Real.log_pow] at hlog
  apply (div_le_iff₀ (Real.log_pos hpr)).mpr
  push_cast at hlog
  linarith only [hlog]

end IntervalsTuran.OriginalProof.Section2.GeneralPGL
