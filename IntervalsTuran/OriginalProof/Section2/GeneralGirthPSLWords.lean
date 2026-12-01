/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLReduction
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthArithmetic

/-! # Closed reduced PSL quaternion words for every square-residue parameter -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

private theorem reduced_return_lift (a : Parameters p) {n : ℕ} (hn : 0 < n)
    (w : LPSReducedWord a.degreePrime.pos n) (hc : wordProduct a w.1.1 = 1) :
    ∃ z b c d : ℤ, (b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
      (p : ℤ)^n = z^2 + (2*(a.q : ℤ))^2*(b^2+c^2+d^2) := by
  let t := lpsQuaternionWordProduct w.1.1
  let aux := lpsResiduePrimeSequence a.degreePrime a.degreeModFour 0
  have hnorm : t.norm = (p : ℤ)^n := by
    simpa only [w.1.2] using norm_lpsQuaternionWordProduct aux w.1.1
  have hnon := GeneralLPS.primitive_norm_power_has_nonzero_imaginary a.degreePrime hn t
    hnorm (GeneralLPS.reducedWord_primitive aux hn w)
  have hpar : t.HasLPSParity := hasLPSParity_lpsQuaternionWordProduct aux _
  obtain ⟨hb,hc,hd⟩ := (wordProduct_eq_one_iff a w.1.1).mp hc
  have hqodd := a.prime.odd_of_ne_two (ne_of_gt a.two_lt)
  have hcop : IsCoprime (2 : ℤ) (a.q : ℤ) := (Nat.coprime_two_left.mpr hqodd).isCoprime
  obtain ⟨b,hb'⟩ := hcop.mul_dvd hpar.2.1.two_dvd hb
  obtain ⟨c,hc'⟩ := hcop.mul_dvd hpar.2.2.1.two_dvd hc
  obtain ⟨d,hd'⟩ := hcop.mul_dvd hpar.2.2.2.two_dvd hd
  refine ⟨t.a,b,c,d,?_,?_⟩
  · rcases hnon with h | h | h
    · exact Or.inl (fun he => h (by simpa [he] using hb'))
    · exact Or.inr (.inl (fun he => h (by simpa [he] using hc')))
    · exact Or.inr (.inr (fun he => h (by simpa [he] using hd')))
  · rw [← hnorm]
    dsimp only [LPSQuaternion.norm]
    change t.b = _ at hb'
    change t.c = _ at hc'
    change t.d = _ at hd'
    rw [hb',hc',hd']
    ring

theorem reducedWord_length_bound (a : Parameters p) {n : ℕ} (hn : 0 < n)
    (w : LPSReducedWord a.degreePrime.pos n) (hc : wordProduct a w.1.1 = 1) :
    4*a.q^2 ≤ p^n := by
  obtain ⟨z,b,c,d,h,he⟩ := reduced_return_lift a hn w hc
  have hs : 0 < b^2+c^2+d^2 := by
    rcases h with hb | hc | hd
    · linarith [sq_pos_of_ne_zero hb,sq_nonneg c,sq_nonneg d]
    · linarith [sq_pos_of_ne_zero hc,sq_nonneg b,sq_nonneg d]
    · linarith [sq_pos_of_ne_zero hd,sq_nonneg b,sq_nonneg c]
  have hone : 1 ≤ b^2+c^2+d^2 := by omega
  have hmul := mul_le_mul_of_nonneg_left hone (sq_nonneg (2*(a.q : ℤ)))
  have hz : 4*(a.q : ℤ)^2 ≤ (p : ℤ)^n := by nlinarith only [hmul,he,sq_nonneg z]
  exact_mod_cast hz

theorem reducedWord_even_length_bound (a : Parameters p) {n : ℕ} (hn : 0 < n) (hev : Even n)
    (w : LPSReducedWord a.degreePrime.pos n) (hc : wordProduct a w.1.1 = 1) :
    a.q^4 ≤ 4 * p^n := by
  obtain ⟨z,b,c,d,h,he⟩ := reduced_return_lift a hn w hc
  apply GeneralPGL.four_mul_pow_bound_of_even a.degreePrime.pos a.two_lt a.degree_nonzero hev
    (z := z) (b := 2*b) (c := 2*c) (d := 2*d)
  · simpa using h
  · rw [he]; ring

theorem label_ne_one (a : Parameters p) (hs : p < 4*a.q^2) (t : LPSGeneratorIndex p) :
    label a t ≠ 1 := by
  intro h
  let w : LPSReducedWord a.degreePrime.pos 1 := ⟨⟨[t],rfl⟩,List.IsChain.singleton _⟩
  have hc : wordProduct a w.1.1 = 1 := by simp [w,wordProduct,h]
  have hb := reducedWord_length_bound a (by decide : 0 < 1) w hc
  simp only [pow_one] at hb
  omega

theorem label_injective (a : Parameters p) (hs : 2*p < a.q^2) : Function.Injective (label a) := by
  intro t u he
  by_contra hne
  let v := lpsGeneratorConjEquiv a.degreePrime.pos u
  have hr : LPSWordIsReduced a.degreePrime.pos [t,v] := by
    apply List.IsChain.cons_cons
    · exact fun h => hne ((lpsGeneratorConjEquiv a.degreePrime.pos).injective h).symm
    · exact List.IsChain.singleton _
  let w : LPSReducedWord a.degreePrime.pos 2 := ⟨⟨[t,v],rfl⟩,hr⟩
  have hc : wordProduct a w.1.1 = 1 := by simp [wordProduct,w,v,he]
  have hb := reducedWord_even_length_bound a (by decide : 0 < 2) (by decide) w hc
  have ht := Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0)
  nlinarith only [ht,hb]

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
