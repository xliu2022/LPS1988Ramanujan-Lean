/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralLPSGirthArithmetic
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSFamilyArithmetic

/-! # LPS Lemma 3.1 and Corollary 3.2

The eight choices of left unit are encoded by an axis and a sign. The
recursive reduced-word type is the disjoint union over 2r+m=n. Its value
is p^r times the product of the m original norm-p integral generators.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.QuaternionFactorization
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

def unitAxis : Fin 4 → LPSQuaternion :=
  ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

def signedUnit (i : Fin 4) (neg : Bool) : LPSQuaternion :=
  if neg then -unitAxis i else unitAxis i

theorem unitAxis_norm (i : Fin 4) : (unitAxis i).norm = 1 := by
  fin_cases i <;> norm_num [unitAxis, LPSQuaternion.norm]

theorem signedUnit_norm (i : Fin 4) (b : Bool) : (signedUnit i b).norm = 1 := by
  cases b <;> fin_cases i <;> norm_num [signedUnit,unitAxis,LPSQuaternion.norm]

private theorem unitAxis_mul_conj (i : Fin 4) : unitAxis i * (unitAxis i).conj = 1 := by
  rw [LPSQuaternion.mul_conj_self, unitAxis_norm]
  apply LPSQuaternion.ext <;> simp [lpsScaleQuaternion]

private theorem prime_pow_mod_four (hp4 : p % 4 = 1) (n : ℕ) : p^n % 4 = 1 := by
  rw [Nat.pow_mod, hp4, one_pow]
  decide

private theorem exists_axis (hp4 : p % 4 = 1) (n : ℕ) (t : LPSQuaternion)
    (hnorm : t.norm = (p : ℤ)^n) : ∃ i, ((unitAxis i).conj * t).HasLPSParity := by
  have h : t.norm = (p^n : ℕ) := by exact_mod_cast hnorm
  rcases exactly_one_odd_coordinate (prime_pow_mod_four hp4 n) t h with he | he | he | he
  all_goals
    simp only [Int.not_odd_iff_even] at he
    obtain ⟨ha,hb,hc,hd⟩ := he
  · exact ⟨0, by simpa [unitAxis,LPSQuaternion.HasLPSParity] using And.intro ha ⟨hb,hc,hd⟩⟩
  · exact ⟨1, by simpa [unitAxis,LPSQuaternion.HasLPSParity] using And.intro hb ⟨ha,hd,hc⟩⟩
  · exact ⟨2, by simpa [unitAxis,LPSQuaternion.HasLPSParity] using And.intro hc ⟨hd,ha,hb⟩⟩
  · exact ⟨3, by simpa [unitAxis,LPSQuaternion.HasLPSParity] using And.intro hd ⟨hc,hb,ha⟩⟩

abbrev FullForm (hp : p.Prime) (n : ℕ) :=
  Fin 4 × Bool × LPSAlternatingReducedWord hp.pos n

def fullValue (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) (f : FullForm hp n) :
    LPSQuaternion :=
  signedUnit f.1 f.2.1 *
    lpsAlternatingQuaternionProduct (lpsResiduePrimeSequence hp hp4 0) n f.2.2

theorem fullValue_norm (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) (f : FullForm hp n) :
    (fullValue hp hp4 n f).norm = (p : ℤ)^n := by
  simp [fullValue,signedUnit_norm,norm_lpsAlternatingQuaternionProduct]

def fullFormToShell (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) (f : FullForm hp n) :
    ↥(lpsQuaternionFullShell (p^n)) :=
  ⟨fullValue hp hp4 n f, (mem_lpsQuaternionFullShell_iff (pow_pos hp.pos _) _).mpr
    (by exact_mod_cast fullValue_norm hp hp4 n f)⟩

theorem fullFormToShell_surjective (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    Function.Surjective (fullFormToShell hp hp4 n) := by
  rintro ⟨t, ht⟩
  have hnorm : t.norm = (p : ℤ)^n := by
    exact_mod_cast (mem_lpsQuaternionFullShell_iff (pow_pos hp.pos _) t).mp ht
  obtain ⟨i, hi⟩ := exists_axis hp4 n t hnorm
  let a := lpsResiduePrimeSequence hp hp4 0
  obtain ⟨w,hw | hw⟩ := exists_lpsAlternatingReducedWord_product_eq_or_eq_neg a n
    ((unitAxis i).conj * t) (by simp [unitAxis_norm,hnorm]) hi
  · refine ⟨(i,false,w),Subtype.ext ?_⟩
    change unitAxis i * lpsAlternatingQuaternionProduct a n w = t
    rw [hw,← mul_assoc,unitAxis_mul_conj,one_mul]
  · refine ⟨(i,true,w),Subtype.ext ?_⟩
    change (-unitAxis i) * lpsAlternatingQuaternionProduct a n w = t
    rw [hw,neg_mul_neg,← mul_assoc,unitAxis_mul_conj,one_mul]

/-- Lemma 3.1: evaluation is a bijection from the eight-unit normal forms to the full shell. -/
theorem fullFormToShell_bijective (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ) :
    Function.Bijective (fullFormToShell hp hp4 n) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨fullFormToShell_surjective hp hp4 n,?_⟩
  rw [Fintype.card_coe,card_lpsQuaternionFullShell_eq_eight_mul (pow_pos hp.pos _) (prime_pow_mod_four hp4 n)]
  have hc := card_lpsAlternatingReducedWord_eq_quaternionShell (lpsResiduePrimeSequence hp hp4 0) n
  change Fintype.card (LPSAlternatingReducedWord hp.pos n) = _ at hc
  rw [Fintype.card_coe] at hc
  simp [FullForm,Fintype.card_prod,hc]
  omega

theorem existsUnique_factorization (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ)
    (t : LPSQuaternion) (ht : t.norm = (p : ℤ)^n) :
    ∃! f : FullForm hp n, fullValue hp hp4 n f = t := by
  let t' : ↥(lpsQuaternionFullShell (p^n)) :=
    ⟨t,(mem_lpsQuaternionFullShell_iff (pow_pos hp.pos _) t).mpr (by exact_mod_cast ht)⟩
  obtain ⟨f,hf⟩ := (fullFormToShell_bijective hp hp4 n).2 t'
  exact ⟨f,congrArg Subtype.val hf,fun g hg =>
    (fullFormToShell_bijective hp hp4 n).1 ((Subtype.ext hg).trans hf.symm)⟩

/-- Corollary 3.2: modulo the sign, parity-one quaternions have a unique reduced normal form. -/
theorem parity_factorization_unique (hp : p.Prime) (hp4 : p % 4 = 1) (n : ℕ)
    (t : LPSQuaternion) (ht : t.norm = (p : ℤ)^n) (hpar : t.HasLPSParity) :
    ∃! w : LPSAlternatingReducedWord hp.pos n,
      let u := lpsAlternatingQuaternionProduct (lpsResiduePrimeSequence hp hp4 0) n w
      u = t ∨ u = -t := by
  let a := lpsResiduePrimeSequence hp hp4 0
  obtain ⟨w,hw⟩ := exists_lpsAlternatingReducedWord_product_eq_or_eq_neg a n t ht hpar
  refine ⟨w,hw,?_⟩
  intro v hv
  apply (lpsAlternatingReducedWordToQuaternionShell_bijective a n).1
  apply Subtype.ext
  change lpsNormalizeFirstSign (lpsAlternatingQuaternionProduct a n v) =
    lpsNormalizeFirstSign (lpsAlternatingQuaternionProduct a n w)
  rcases hv with hh | hh <;> rcases hw with hw | hw <;>
    rw [hh,hw] <;> simp [GeneralLPS.normalizeFirstSign_neg hpar.1]

/-- The recursive disjoint union records exactly the factor p^r and a word of length n−2r. -/
theorem alternating_as_scaled_word (a : LPSResiduePrime p) (n : ℕ)
    (f : LPSAlternatingReducedWord a.degreePrime.pos n) :
    ∃ r m : ℕ, ∃ w : LPSReducedWord a.degreePrime.pos m, 2*r+m=n ∧
      lpsAlternatingQuaternionProduct a n f =
        lpsScaleQuaternion ((p : ℤ)^r) (lpsQuaternionWordProduct w.1.1) := by
  have hscale (t : LPSQuaternion) : lpsScaleQuaternion 1 t = t := by
    apply LPSQuaternion.ext <;> simp [lpsScaleQuaternion]
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,0,f,by decide,by simp [lpsAlternatingQuaternionProduct,hscale]⟩
  | one => exact ⟨0,1,f,by decide,by simp [lpsAlternatingQuaternionProduct,hscale]⟩
  | more n ih _ =>
    cases f with
    | inl w => exact ⟨0,n+2,w,by omega,by simp [lpsAlternatingQuaternionProduct,hscale]⟩
    | inr f =>
      obtain ⟨r,m,w,hm,hw⟩ := ih f
      refine ⟨r+1,m,w,by omega,?_⟩
      simp only [lpsAlternatingQuaternionProduct,hw,pow_succ]
      apply LPSQuaternion.ext <;> simp [lpsScaleQuaternion] <;> ring

end IntervalsTuran.OriginalProof.Section2.QuaternionFactorization
