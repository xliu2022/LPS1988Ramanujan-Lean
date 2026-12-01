/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralGirthArithmetic
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLReduction
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSFamilyArithmetic

/-! # Length of a closed nonbacktracking word in the nonsquare LPS graph -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.GeneralPGL
open QEC.Coding.TannerLiftedProduct

variable {p : ℕ}

private theorem word_norm (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    (lpsQuaternionWordProduct w).norm = (p : ℤ) ^ w.length :=
  norm_lpsQuaternionWordProduct (lpsResiduePrimeSequence a.degreePrime a.degreeModFour 0) w

theorem word_length_even (a : Parameters p) (w : List (LPSGeneratorIndex p))
    (h : wordProduct a w = 1) : Even w.length := by
  let t := lpsQuaternionWordProduct w
  obtain ⟨hb, hc, hd⟩ := (wordProduct_eq_one_iff a w).mp h
  have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd t.b a.q).mpr hb
  have hc' := (ZMod.intCast_zmod_eq_zero_iff_dvd t.c a.q).mpr hc
  have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd t.d a.q).mpr hd
  have ht : t.norm = (p : ℤ)^w.length := word_norm a w
  have hnorm := congrArg (fun x : ℤ => (x : ZMod a.q)) ht
  apply even_of_pow_eq_sq_of_nonsquare ((legendreSym.eq_neg_one_iff' a.q).mp a.nonresidue)
    (y := (t.a : ZMod a.q))
  simpa [LPSQuaternion.norm, hb', hc', hd'] using hnorm.symm

/-- Integer form of LPS Theorem 3.4 for actual words in PGL with nonsquare determinant. -/
theorem reducedWord_length_bound (a : Parameters p) {n : ℕ} (hn : 0 < n)
    (w : LPSReducedWord a.degreePrime.pos n) (h : wordProduct a w.1.1 = 1) :
    a.q^4 ≤ 4 * p^n := by
  let t := lpsQuaternionWordProduct w.1.1
  have hnorm : t.norm = (p : ℤ)^n := by simpa [w.1.2] using word_norm a w.1.1
  have hprim := GeneralLPS.reducedWord_primitive
    (lpsResiduePrimeSequence a.degreePrime a.degreeModFour 0) hn w
  have hnon := GeneralLPS.primitive_norm_power_has_nonzero_imaginary
    a.degreePrime hn t hnorm hprim
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := (wordProduct_eq_one_iff a w.1.1).mp h
  change t.b = _ at hb
  change t.c = _ at hc
  change t.d = _ at hd
  apply four_mul_pow_bound a.degreePrime.pos a.two_lt a.degree_nonzero
    ((legendreSym.eq_neg_one_iff' a.q).mp a.nonresidue) (z := t.a) (b := b) (c := c) (d := d)
  · rcases hnon with hn | hn | hn
    · exact Or.inl (fun he => hn (by simp [hb, he]))
    · exact Or.inr (.inl (fun he => hn (by simp [hc, he])))
    · exact Or.inr (.inr (fun he => hn (by simp [hd, he])))
  · rw [← hnorm]
    simp only [LPSQuaternion.norm, hb, hc, hd]
    ring

theorem label_ne_one (a : Parameters p) (t : LPSGeneratorIndex p) : label a t ≠ 1 := by
  intro he
  have h : wordProduct a [t] = 1 := by simpa [wordProduct] using he
  have := word_length_even a [t] h
  norm_num at this

/-- When q² > 2p, projective reduction cannot identify two distinct quaternion labels. -/
theorem label_injective (a : Parameters p) (hsize : 2*p < a.q^2) : Function.Injective (label a) := by
  intro t u he
  by_contra hne
  let v := lpsGeneratorConjEquiv a.degreePrime.pos u
  have hred : LPSWordIsReduced a.degreePrime.pos [t,v] := by
    apply List.IsChain.cons_cons
    · exact fun h => hne ((lpsGeneratorConjEquiv a.degreePrime.pos).injective h).symm
    · exact List.IsChain.singleton _
  let w : LPSReducedWord a.degreePrime.pos 2 := ⟨⟨[t,v],rfl⟩,hred⟩
  have hc : wordProduct a w.1.1 = 1 := by simp [wordProduct,w,v,he]
  have hb := reducedWord_length_bound a (by decide : 0 < 2) w hc
  have ht := Nat.pow_lt_pow_left hsize (by decide : 2 ≠ 0)
  nlinarith only [ht, hb]

end IntervalsTuran.OriginalProof.Section2.GeneralPGL
