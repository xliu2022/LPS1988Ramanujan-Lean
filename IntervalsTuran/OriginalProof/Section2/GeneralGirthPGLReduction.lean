/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
The projective scalar criterion generalizes QudeLeap/Lean-QECert,
LPSQuaternionReduction.lean at c0ff74952c65b48e2ba5430fc4dfa4459d120440
(Apache 2.0). The same splitting matrices are used on both determinant classes.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralLPSGirthArithmetic

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.GeneralPGL

open QEC.Coding.TannerLiftedProduct

/-- The nonsquare branch of LPS, with no size restriction on the two primes. -/
structure Parameters (p : ℕ) where
  degreePrime : p.Prime
  degreeModFour : p % 4 = 1
  q : ℕ
  prime : q.Prime
  modFour : q % 4 = 1
  nonresidue : @legendreSym q ⟨prime⟩ p = -1

variable {p : ℕ}
instance (a : Parameters p) : Fact a.q.Prime := ⟨a.prime⟩

theorem Parameters.two_lt (a : Parameters p) : 2 < a.q := by
  have h := a.modFour
  have h' := a.prime.two_le
  omega

theorem Parameters.degree_nonzero (a : Parameters p) : (p : ZMod a.q) ≠ 0 := by
  intro h
  have hns := (legendreSym.eq_neg_one_iff' a.q).mp a.nonresidue
  exact hns (by rw [h]; exact ⟨0, by simp⟩)

theorem projective_eq_one_iff (q : ℕ) [Fact q.Prime] (hq : 2 < q)
    (t : lpsQuaternionAwaySubmonoid q) :
    lpsQuaternionAwayPGL q t = 1 ↔
      (q : ℤ) ∣ t.1.b ∧
        (q : ℤ) ∣ t.1.c ∧
          (q : ℤ) ∣ t.1.d := by
  rw [lpsQuaternionAwayPGL_apply,
    Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨lambda, hlambda⟩
    have hval := congrArg Units.val hlambda
    have h00 := congrFun (congrFun hval (0 : Fin 2)) (0 : Fin 2)
    have h01 := congrFun (congrFun hval (0 : Fin 2)) (1 : Fin 2)
    have h10 := congrFun (congrFun hval (1 : Fin 2)) (0 : Fin 2)
    have h11 := congrFun (congrFun hval (1 : Fin 2)) (1 : Fin 2)
    simp [Matrix.GeneralLinearGroup.scalar, lpsQuaternionAwayGL,
      lpsQuaternionMatrix] at h00 h01 h10 h11
    have h2 : (2 : ZMod q) ≠ 0 := by
      intro hz
      change ((2 : ℕ) : ZMod q) = 0 at hz
      rw [ZMod.natCast_eq_zero_iff] at hz
      have hqle : q ≤ 2 := Nat.le_of_dvd (by omega) hz
      omega
    have hc : (t.1.c : ZMod q) = 0 := by
      have hzero : (2 : ZMod q) * (t.1.c : ZMod q) = 0 := by
        linear_combination h10 - h01
      exact (mul_eq_zero.mp hzero).resolve_left h2
    have hu : (t.1.b : ZMod q) * lpsResidueX q +
        (t.1.d : ZMod q) * lpsResidueY q = 0 := by
      have hzero : (2 : ZMod q) *
          ((t.1.b : ZMod q) * lpsResidueX q +
            (t.1.d : ZMod q) * lpsResidueY q) = 0 := by
        linear_combination -h00 + h11
      exact (mul_eq_zero.mp hzero).resolve_left h2
    have hv : -(t.1.b : ZMod q) * lpsResidueY q +
        (t.1.d : ZMod q) * lpsResidueX q = 0 := by
      have hzero : (2 : ZMod q) *
          (-(t.1.b : ZMod q) * lpsResidueY q +
            (t.1.d : ZMod q) * lpsResidueX q) = 0 := by
        linear_combination -h01 - h10
      exact (mul_eq_zero.mp hzero).resolve_left h2
    have hroot := lpsResidueX_sq_add_lpsResidueY_sq_add_one q
    have hb : (t.1.b : ZMod q) = 0 := by
      linear_combination
        -lpsResidueX q * hu + lpsResidueY q * hv +
          (t.1.b : ZMod q) * hroot
    have hd : (t.1.d : ZMod q) = 0 := by
      linear_combination
        -lpsResidueY q * hu - lpsResidueX q * hv +
          (t.1.d : ZMod q) * hroot
    exact ⟨
      (ZMod.intCast_zmod_eq_zero_iff_dvd t.1.b q).mp hb,
      (ZMod.intCast_zmod_eq_zero_iff_dvd t.1.c q).mp hc,
      (ZMod.intCast_zmod_eq_zero_iff_dvd t.1.d q).mp hd⟩
  · rintro ⟨hbDiv, hcDiv, hdDiv⟩
    have hb : (t.1.b : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd t.1.b q).mpr hbDiv
    have hc : (t.1.c : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd t.1.c q).mpr hcDiv
    have hd : (t.1.d : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd t.1.d q).mpr hdDiv
    have haSq : (t.1.a : ZMod q) ^ 2 = (t.1.norm : ZMod q) := by
      simp [LPSQuaternion.norm, hb, hc, hd]
    have ha : (t.1.a : ZMod q) ≠ 0 := by
      intro haZero
      have hnormZero : (t.1.norm : ZMod q) = 0 := by
        rw [← haSq, haZero]
        simp
      exact (isUnit_iff_ne_zero.mp t.2) hnormZero
    refine ⟨Units.mk0 (t.1.a : ZMod q) ha, ?_⟩
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change Matrix.scalar (Fin 2) (t.1.a : ZMod q) i j =
      lpsQuaternionMatrix q t.1 i j
    fin_cases i <;> fin_cases j <;>
      simp [lpsQuaternionMatrix, hb, hc, hd] <;>
      rfl


/-- The actual quaternion generators reduced in PGL, without choosing a square root of p. -/
def awayGenerator (a : Parameters p) (t : LPSGeneratorIndex p) :
    lpsQuaternionAwaySubmonoid a.q :=
  ⟨t.1, isUnit_iff_ne_zero.mpr (by
    rw [norm_eq_of_mem_lpsQuaternionShell a.degreePrime.pos t.2]
    exact_mod_cast a.degree_nonzero)⟩

def label (a : Parameters p) (t : LPSGeneratorIndex p) : PGL(2, ZMod a.q) :=
  lpsQuaternionAwayPGL a.q (awayGenerator a t)

def wordProduct (a : Parameters p) (w : List (LPSGeneratorIndex p)) : PGL(2, ZMod a.q) :=
  (w.map (label a)).prod

def awayWord (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    lpsQuaternionAwaySubmonoid a.q := (w.map (awayGenerator a)).prod

theorem awayWord_val (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    (awayWord a w).1 = lpsQuaternionWordProduct w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change x.1 * (awayWord a xs).1 = _
    rw [ih, lpsQuaternionWordProduct_cons]

theorem wordProduct_eq_away (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    wordProduct a w = lpsQuaternionAwayPGL a.q (awayWord a w) := by
  simp only [wordProduct, awayWord, map_list_prod, List.map_map]
  rfl

theorem wordProduct_eq_one_iff (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    wordProduct a w = 1 ↔
      (a.q : ℤ) ∣ (lpsQuaternionWordProduct w).b ∧
      (a.q : ℤ) ∣ (lpsQuaternionWordProduct w).c ∧
      (a.q : ℤ) ∣ (lpsQuaternionWordProduct w).d := by
  rw [wordProduct_eq_away, projective_eq_one_iff a.q a.two_lt, awayWord_val]

@[simp] theorem label_conj (a : Parameters p) (t : LPSGeneratorIndex p) :
    label a (lpsGeneratorConjEquiv a.degreePrime.pos t) = (label a t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  change lpsQuaternionAwayPGL a.q _ * lpsQuaternionAwayPGL a.q _ = 1
  rw [← map_mul, projective_eq_one_iff a.q a.two_lt]
  change (a.q : ℤ) ∣ (t.1.conj * t.1).b ∧
      (a.q : ℤ) ∣ (t.1.conj * t.1).c ∧ (a.q : ℤ) ∣ (t.1.conj * t.1).d
  rw [LPSQuaternion.conj_mul_self]
  simp [lpsScaleQuaternion]

end IntervalsTuran.OriginalProof.Section2.GeneralPGL
