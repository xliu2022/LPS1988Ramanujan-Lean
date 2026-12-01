/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSPrimitiveShell
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Int.Basic

/-!
# An integer lower bound for a nonempty closed reduced LPS word

At degree prime `137`, a reduced word has a primitive integer quaternion.
A positive-length primitive quaternion cannot be real: otherwise its norm
would force every coordinate to be divisible by `137`. A closed word has
each imaginary coordinate divisible by the odd residue prime `q`; these
coordinates are also even. At least one is therefore a nonzero multiple
of `2*q`, giving `4*q^2 ≤ 137^length`.

The proof uses the actual quaternion and actual PSL₂ return condition.
It has no spectral, generation, connectivity or coefficient-growth premise.
The graph-theoretic passage from cycles to reduced words is separate.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- A primitive integer quaternion of positive `137`-power norm has a
nonzero imaginary coordinate. -/
theorem primitive_norm_power_has_nonzero_imaginary {n : ℕ}
    (hn : 0 < n) (a : Quaternion ℤ)
    (hnorm : Quaternion.normSq a = (137 : ℤ)^n)
    (hprimitive : ¬ CoordinatesDvd 137 a) :
    a.imI ≠ 0 ∨ a.imJ ≠ 0 ∨ a.imK ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hi, hj, hk⟩ := h
  have hre : a.re^2 = (137 : ℤ)^n := by
    simpa only [Quaternion.normSq_def', hi, hj, hk, zero_pow (by decide : 2 ≠ 0),
      add_zero] using hnorm
  have hdiv : (137 : ℤ) ∣ a.re^2 := by
    rw [hre]
    cases n with
    | zero => omega
    | succ m =>
      rw [pow_succ']
      exact dvd_mul_right _ _
  have hp : Prime (137 : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hr : (137 : ℤ) ∣ a.re := hp.dvd_of_dvd_pow hdiv
  exact hprimitive ⟨hr, by simp only [hi, dvd_zero],
    by simp only [hj, dvd_zero], by simp only [hk, dvd_zero]⟩

/-- A nonzero even multiple of an odd integer has square at least
four times that integer's square. -/
theorem four_mul_sq_le_sq_of_nonzero_even_multiple {q x : ℤ}
    (hq : Odd q) (hx : Even x) (hd : q ∣ x) (hne : x ≠ 0) :
    4 * q^2 ≤ x^2 := by
  obtain ⟨b, hb⟩ := exists_two_mul_multiple_of_even hq hx hd
  have hbne : b ≠ 0 := by
    intro h
    apply hne
    simpa only [h, mul_zero] using hb
  have hbsq : 1 ≤ b^2 := by
    have hpos : 0 < b^2 := sq_pos_of_ne_zero hbne
    omega
  calc
    4 * q^2 = (4 * q^2) * 1 := by ring
    _ ≤ (4 * q^2) * b^2 :=
      mul_le_mul_of_nonneg_left hbsq (by positivity)
    _ = x^2 := by rw [hb]; ring

/-- The integer arithmetic estimate underlying the nonbipartite LPS
girth bound. It is stated directly for native integer quaternions. -/
theorem primitive_return_norm_lower_bound {q n : ℕ}
    (hq : Odd (q : ℤ)) (hn : 0 < n) (a : Quaternion ℤ)
    (hnorm : Quaternion.normSq a = (137 : ℤ)^n)
    (hparity : LPSParity a)
    (hprimitive : ¬ CoordinatesDvd 137 a)
    (hreturn : (q : ℤ) ∣ a.imI ∧ (q : ℤ) ∣ a.imJ ∧ (q : ℤ) ∣ a.imK) :
    4 * (q : ℤ)^2 ≤ (137 : ℤ)^n := by
  have him := primitive_norm_power_has_nonzero_imaginary hn a hnorm hprimitive
  rw [← hnorm, Quaternion.normSq_def']
  rcases him with hi | hj | hk
  · have hbound := four_mul_sq_le_sq_of_nonzero_even_multiple
      hq hparity.2.1 hreturn.1 hi
    nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imK]
  · have hbound := four_mul_sq_le_sq_of_nonzero_even_multiple
      hq hparity.2.2.1 hreturn.2.1 hj
    nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imK]
  · have hbound := four_mul_sq_le_sq_of_nonzero_even_multiple
      hq hparity.2.2.2 hreturn.2.2 hk
    nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ]

/-- Every nonempty reduced word returning to the identity in the actual
PSL₂ generators satisfies the integral girth estimate. -/
theorem closed_reduced_word_length_bound (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (w : List IntegerGenerator)
    (hr : WordIsReduced w) (hne : w ≠ []) (hclosed : wordPSL q hq D w = 1) :
    4 * q^2 ≤ 137^w.length := by
  have hqodd : Odd (q : ℤ) :=
    ((Fact.out : q.Prime).odd_of_ne_two (by omega)).natCast
  have hlen : 0 < w.length := List.length_pos_iff.mpr hne
  have hb : 4 * (q : ℤ)^2 ≤ (137 : ℤ)^w.length :=
    primitive_return_norm_lower_bound hqodd hlen (wordQuaternion w)
      (normSq_wordQuaternion w) (wordQuaternion_lpsParity w)
      (primitive_wordQuaternion w hr) ((wordPSL_eq_one_iff q hq D w).mp hclosed)
  exact_mod_cast hb

/-- A fixed-length reduced-word wrapper for the same estimate. -/
theorem reducedWord_length_bound (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) {n : ℕ} (hn : 0 < n)
    (w : ReducedWord n) (hclosed : wordPSL q hq D w.val.val = 1) :
    4 * q^2 ≤ 137^n := by
  have hne : w.val.val ≠ [] := by
    intro hw
    have hlen := w.val.property
    rw [hw, List.length_nil] at hlen
    omega
  simpa only [w.val.property] using
    closed_reduced_word_length_bound q hq D w.val.val w.property hne hclosed

/-- A positive-length closed reduced word, packaged as the existing
finite subtype, has the same lower bound. -/
theorem closedReducedWord_length_bound (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) {n : ℕ} (hn : 0 < n)
    (w : ClosedReducedWord q hq D n) : 4 * q^2 ≤ 137^n :=
  reducedWord_length_bound q hq D hn w.val w.property

/-- The primitive-shell version is useful independently of graph walks. -/
theorem primitiveClosedShell_norm_lower_bound {q n : ℕ}
    (hq : Odd (q : ℤ)) (hn : 0 < n) (a : PrimitiveClosedShell q n) :
    4 * q^2 ≤ 137^n := by
  have hb := primitive_return_norm_lower_bound hq hn a.val.val.val
    a.val.val.property.1 (normalizedShell_parity a.val.val) a.property a.val.property
  exact_mod_cast hb

/-- The logarithmic form of the integer estimate. The factor `4` is
discarded here to obtain the bound stated in LPS Theorem 3.4. -/
theorem log_length_bound_of_four_mul_sq_le_pow {q n : ℕ} (hq : 0 < q)
    (hbound : 4 * q^2 ≤ 137^n) :
    2 * Real.log (q : ℝ) / Real.log 137 ≤ (n : ℝ) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hbr : 4 * (q : ℝ)^2 ≤ (137 : ℝ)^n := by exact_mod_cast hbound
  have hsmall : (q : ℝ)^2 ≤ (137 : ℝ)^n := by
    nlinarith [sq_nonneg (q : ℝ)]
  have hlog := Real.log_le_log (pow_pos hqr 2) hsmall
  have hlog' : 2 * Real.log (q : ℝ) ≤ (n : ℝ) * Real.log 137 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hlog
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 137))).mpr hlog'

/-- The original logarithmic lower bound for each nonempty closed reduced
word in the fixed-degree PSL₂ construction. -/
theorem closed_reduced_word_log_length_bound (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (w : List IntegerGenerator)
    (hr : WordIsReduced w) (hne : w ≠ []) (hclosed : wordPSL q hq D w = 1) :
    2 * Real.log (q : ℝ) / Real.log 137 ≤ (w.length : ℝ) :=
  log_length_bound_of_four_mul_sq_le_pow (by omega)
    (closed_reduced_word_length_bound q hq D w hr hne hclosed)

end IntervalsTuran.OriginalProof.Section2.LPS
