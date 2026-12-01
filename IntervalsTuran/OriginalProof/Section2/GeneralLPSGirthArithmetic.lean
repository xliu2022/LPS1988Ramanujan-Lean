/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSQuaternionFactorization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Girth arithmetic for arbitrary LPS degree primes

The proved quaternion factorization bijection implies that a reduced word
has primitive quaternion product: a nonprimitive product would have a second
normal form in the shorter summand. A nonempty primitive word cannot be real.
For a projectively closed word, a nonzero imaginary coordinate is divisible
by `2q`, giving the actual integer estimate `4q² ≤ p^length`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS

open QEC.Coding.TannerLiftedProduct

variable {p : ℕ}

theorem normalizeFirstSign_neg {t : LPSQuaternion} (ht : Odd t.a) :
    lpsNormalizeFirstSign (-t) = lpsNormalizeFirstSign t := by
  have hne : t.a ≠ 0 := by
    intro h
    simp [h] at ht
  by_cases h : 0 < t.a
  · have hneg : ¬ 0 < (-t).a := by rw [LPSQuaternion.neg_a]; omega
    simp only [lpsNormalizeFirstSign, ite_eq_right hneg, ite_eq_left h]
    apply LPSQuaternion.ext <;> simp
  · have hneg : 0 < (-t).a := by rw [LPSQuaternion.neg_a]; omega
    simp only [lpsNormalizeFirstSign, ite_eq_left hneg, ite_eq_right h]
    apply LPSQuaternion.ext <;> simp

/-- Uniqueness of the actual factorization rules out divisibility of every
coordinate of a nonempty reduced product by the degree prime. -/
theorem reducedWord_primitive (a : LPSResiduePrime p) {n : ℕ} (hn : 0 < n)
    (word : LPSReducedWord a.degreePrime.pos n) :
    ¬ (lpsQuaternionWordProduct word.1.1).CoordinatesDvd (p : ℤ) := by
  have hnorm : (lpsQuaternionWordProduct word.1.1).norm = (p : ℤ) ^ n := by
    simpa only [word.1.2] using norm_lpsQuaternionWordProduct a word.1.1
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      exact not_coordinatesDvd_of_norm_eq_prime a.degreePrime _ (by simpa using hnorm)
    | succ m =>
      intro hdiv
      let t := lpsQuaternionWordProduct word.1.1
      let u := lpsQuaternionDiv (p : ℤ) t
      have huNorm : u.norm = (p : ℤ) ^ m :=
        norm_lpsQuaternionDiv_of_prime_pow a.degreePrime hdiv hnorm
      have htParity : t.HasLPSParity := hasLPSParity_lpsQuaternionWordProduct a _
      have hpNeTwo : p ≠ 2 := by have h := a.degreeModFour; omega
      have hpOdd : Odd (p : ℤ) := (a.degreePrime.odd_of_ne_two hpNeTwo).natCast
      have huParity : u.HasLPSParity := hasLPSParity_lpsQuaternionDiv hpOdd hdiv htParity
      obtain ⟨short, hshort⟩ :=
        exists_lpsAlternatingReducedWord_product_eq_or_eq_neg a m u huNorm huParity
      have heq :
          lpsAlternatingReducedWordToQuaternionShell a (m + 2) (Sum.inl word) =
            lpsAlternatingReducedWordToQuaternionShell a (m + 2) (Sum.inr short) := by
        apply Subtype.ext
        change lpsNormalizeFirstSign t =
          lpsNormalizeFirstSign (lpsScaleQuaternion (p : ℤ)
            (lpsAlternatingQuaternionProduct a m short))
        rcases hshort with hshort | hshort
        · rw [hshort]
          exact congrArg lpsNormalizeFirstSign (lpsScaleQuaternion_div_eq hdiv).symm
        · rw [hshort, lpsScaleQuaternion_neg]
          change lpsNormalizeFirstSign t =
            lpsNormalizeFirstSign (-lpsScaleQuaternion (p : ℤ)
              (lpsQuaternionDiv (p : ℤ) t))
          rw [lpsScaleQuaternion_div_eq hdiv]
          exact (normalizeFirstSign_neg htParity.1).symm
      have hbad := (lpsAlternatingReducedWordToQuaternionShell_bijective a (m + 2)).1 heq
      cases hbad

/-- Positive prime-power norm and primitivity force a nonreal quaternion. -/
theorem primitive_norm_power_has_nonzero_imaginary (hp : p.Prime) {n : ℕ}
    (hn : 0 < n) (t : LPSQuaternion) (hnorm : t.norm = (p : ℤ) ^ n)
    (hprimitive : ¬ t.CoordinatesDvd (p : ℤ)) :
    t.b ≠ 0 ∨ t.c ≠ 0 ∨ t.d ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hb, hc, hd⟩ := h
  have ha : t.a ^ 2 = (p : ℤ) ^ n := by
    simpa [LPSQuaternion.norm, hb, hc, hd] using hnorm
  have hdiv : (p : ℤ) ∣ t.a ^ 2 := by
    rw [ha]
    cases n with
    | zero => omega
    | succ m => rw [pow_succ']; exact dvd_mul_right _ _
  have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  exact hprimitive ⟨hpz.dvd_of_dvd_pow hdiv, by simp [hb], by simp [hc], by simp [hd]⟩

theorem sq_le_sq_of_dvd_of_ne_zero {m x : ℤ} (hdiv : m ∣ x) (hx : x ≠ 0) :
    m ^ 2 ≤ x ^ 2 := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk : k ≠ 0 := by intro h; simp [h] at hx
  have hk2 : 1 ≤ k ^ 2 := by have h := sq_pos_of_ne_zero hk; omega
  nlinarith [sq_nonneg m, mul_le_mul_of_nonneg_left hk2 (sq_nonneg m)]

/-- The integral LPS girth estimate for every nonempty reduced word. -/
theorem reducedWord_length_bound (a : LPSResiduePrime p) {n : ℕ} (hn : 0 < n)
    (word : LPSReducedWord a.degreePrime.pos n)
    (hclosed : lpsPSLWordProduct a word.1.1 = 1) : 4 * a.q ^ 2 ≤ p ^ n := by
  have ht := (lpsPSLWordProduct_eq_one_iff_mem_traceCongruenceShell a word.1.1).mp hclosed
  have hpos := pow_pos a.degreePrime.pos word.1.1.length
  have htrace := (mem_lpsTraceCongruenceShell_iff hpos _).mp ht
  have hnorm : (lpsQuaternionWordProduct word.1.1).norm = (p : ℤ) ^ n := by
    simpa only [word.1.2] using norm_lpsQuaternionWordProduct a word.1.1
  have him := primitive_norm_power_has_nonzero_imaginary a.degreePrime hn _ hnorm
    (reducedWord_primitive a hn word)
  have hbound : ((2 * a.q : ℕ) : ℤ) ^ 2 ≤ (p : ℤ) ^ n := by
    rw [← hnorm]
    rcases him with hb | hc | hd
    · have h := sq_le_sq_of_dvd_of_ne_zero htrace.2.1 hb
      push_cast at h
      dsimp [LPSQuaternion.norm]
      nlinarith [sq_nonneg (lpsQuaternionWordProduct word.1.1).a,
        sq_nonneg (lpsQuaternionWordProduct word.1.1).c,
        sq_nonneg (lpsQuaternionWordProduct word.1.1).d]
    · have h := sq_le_sq_of_dvd_of_ne_zero htrace.2.2.1 hc
      push_cast at h
      dsimp [LPSQuaternion.norm]
      nlinarith [sq_nonneg (lpsQuaternionWordProduct word.1.1).a,
        sq_nonneg (lpsQuaternionWordProduct word.1.1).b,
        sq_nonneg (lpsQuaternionWordProduct word.1.1).d]
    · have h := sq_le_sq_of_dvd_of_ne_zero htrace.2.2.2 hd
      push_cast at h
      dsimp [LPSQuaternion.norm]
      nlinarith [sq_nonneg (lpsQuaternionWordProduct word.1.1).a,
        sq_nonneg (lpsQuaternionWordProduct word.1.1).b,
        sq_nonneg (lpsQuaternionWordProduct word.1.1).c]
  have hn' : (2 * a.q) ^ 2 ≤ p ^ n := by exact_mod_cast hbound
  nlinarith

theorem log_length_bound_of_four_mul_sq_le_pow {q n : ℕ} (hp : 1 < p) (hq : 0 < q)
    (hbound : 4 * q ^ 2 ≤ p ^ n) :
    2 * Real.log (q : ℝ) / Real.log (p : ℝ) ≤ (n : ℝ) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpr : 1 < (p : ℝ) := by exact_mod_cast hp
  have hbr : 4 * (q : ℝ) ^ 2 ≤ (p : ℝ) ^ n := by exact_mod_cast hbound
  have hsmall : (q : ℝ) ^ 2 ≤ (p : ℝ) ^ n := by nlinarith [sq_nonneg (q : ℝ)]
  have hlog := Real.log_le_log (pow_pos hqr 2) hsmall
  have hlog' : 2 * Real.log (q : ℝ) ≤ (n : ℝ) * Real.log (p : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
  exact (div_le_iff₀ (Real.log_pos hpr)).mpr hlog'

end IntervalsTuran.OriginalProof.Section2.GeneralLPS
