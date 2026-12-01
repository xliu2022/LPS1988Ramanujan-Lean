/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLReduction
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSFamilyArithmetic

/-! # Actual projective special-linear generators without a size restriction -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct
open QEC.Coding.BalancedProduct.LPSArithmetic

structure Parameters (p : ℕ) where
  degreePrime : p.Prime
  degreeModFour : p % 4 = 1
  q : ℕ
  prime : q.Prime
  modFour : q % 4 = 1
  residue : @legendreSym q ⟨prime⟩ p = 1

variable {p : ℕ}
instance (a : Parameters p) : Fact a.q.Prime := ⟨a.prime⟩

theorem Parameters.two_lt (a : Parameters p) : 2 < a.q := by
  have h := a.modFour
  have h' := a.prime.two_le
  omega

theorem Parameters.degree_nonzero (a : Parameters p) : (p : ZMod a.q) ≠ 0 := by
  intro h
  have hz : ((p : ℤ) : ZMod a.q) = 0 := by exact_mod_cast h
  have hzero : legendreSym a.q p = 0 := (legendreSym.eq_zero_iff a.q _).mpr hz
  linarith only [hzero,a.residue]

def awayGenerator (a : Parameters p) (t : LPSGeneratorIndex p) :
    lpsQuaternionAwaySubmonoid a.q :=
  ⟨t.1, isUnit_iff_ne_zero.mpr (by
    rw [norm_eq_of_mem_lpsQuaternionShell a.degreePrime.pos t.2]
    exact_mod_cast a.degree_nonzero)⟩

def awayWord (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    lpsQuaternionAwaySubmonoid a.q := (w.map (awayGenerator a)).prod

theorem awayWord_val (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    (awayWord a w).1 = lpsQuaternionWordProduct w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change x.1 * (awayWord a xs).1 = _
    rw [ih, lpsQuaternionWordProduct_cons]

theorem label_mem_toPGL (a : Parameters p) (t : LPSGeneratorIndex p) :
    lpsQuaternionAwayPGL a.q (awayGenerator a t) ∈
        (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod a.q)).range := by
  apply (projectiveDetIsSquare_iff_mem_range_toPGL _).mp
  apply projectiveDetIsSquare_mk_of_det (lpsQuaternionAwayGL a.q (awayGenerator a t))
      _ a.degree_nonzero a.residue
  change (lpsQuaternionMatrix a.q t.1).det = (p : ZMod a.q)
  rw [det_lpsQuaternionMatrix,norm_eq_of_mem_lpsQuaternionShell a.degreePrime.pos t.2]
  norm_cast

def label (a : Parameters p) (t : LPSGeneratorIndex p) : PSL(2, ZMod a.q) :=
  Classical.choose (label_mem_toPGL a t)

theorem toPGL_label (a : Parameters p) (t : LPSGeneratorIndex p) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (label a t) =
    lpsQuaternionAwayPGL a.q (awayGenerator a t) :=
  Classical.choose_spec (label_mem_toPGL a t)

def wordProduct (a : Parameters p) (w : List (LPSGeneratorIndex p)) : PSL(2, ZMod a.q) :=
  (w.map (label a)).prod

theorem wordProduct_eq_away (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL (wordProduct a w) =
      lpsQuaternionAwayPGL a.q (awayWord a w) := by
  simp only [wordProduct, awayWord, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left (fun t _ => toPGL_label a t)

theorem wordProduct_eq_one_iff (a : Parameters p) (w : List (LPSGeneratorIndex p)) :
    wordProduct a w = 1 ↔
      (a.q : ℤ) ∣ (lpsQuaternionWordProduct w).b ∧
      (a.q : ℤ) ∣ (lpsQuaternionWordProduct w).c ∧
      (a.q : ℤ) ∣ (lpsQuaternionWordProduct w).d := by
  rw [← (Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
    (n := Fin 2) (R := ZMod a.q)).eq_iff, map_one, wordProduct_eq_away,
    GeneralPGL.projective_eq_one_iff a.q a.two_lt, awayWord_val]

@[simp] theorem label_conj (a : Parameters p) (t : LPSGeneratorIndex p) :
    label a (lpsGeneratorConjEquiv a.degreePrime.pos t) = (label a t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  rw [map_mul,map_one,toPGL_label,toPGL_label,← map_mul,
    GeneralPGL.projective_eq_one_iff a.q a.two_lt]
  change (a.q : ℤ) ∣ (t.1.conj * t.1).b ∧
      (a.q : ℤ) ∣ (t.1.conj * t.1).c ∧ (a.q : ℤ) ∣ (t.1.conj * t.1).d
  rw [LPSQuaternion.conj_mul_self]
  simp [lpsScaleQuaternion]

def ofResiduePrime (a : LPSResiduePrime p) : Parameters p where
  degreePrime := a.degreePrime
  degreeModFour := a.degreeModFour
  q := a.q
  prime := a.prime
  modFour := a.modFour
  residue := a.residue

theorem label_ofResiduePrime (a : LPSResiduePrime p) (t : LPSGeneratorIndex p) :
    label (ofResiduePrime a) t = lpsQuaternionLabel a t := by
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  exact (toPGL_label (ofResiduePrime a) t).trans (lpsPGLHeckeLabel_eq_toPGL a t)

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
