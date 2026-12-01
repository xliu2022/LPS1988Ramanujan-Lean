module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthMatrixComparison
public import IntervalsTuran.OriginalProof.Section2.LPSPadicSplitting
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSQuaternionPrimeFactor
public import Mathlib.NumberTheory.Padics.RingHoms
/-! The norm-p generators realize each projective direction once in the
residue of the original integral p-adic splitting. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups LinearAlgebra.Projectivization
namespace IntervalsTuran.OriginalProof.Section2.LPSMatrixComparison
open QEC.Coding.TannerLiftedProduct

theorem exists_unique_kernel_label (p : ℕ) [Fact p.Prime] (h4 : p%4=1)
    (i : ZMod p) (hi : i^2 = -1) (K : Submodule (ZMod p) (Fin 2 → ZMod p))
    (hk : Module.finrank (ZMod p) K = 1) :
    ∃! b : LPSGeneratorIndex p, LinearMap.ker (Matrix.toLin' (paperMatrix i b.1)) = K := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨C,hC⟩ := simultaneous_conjugacy p (by have := hp.two_le; omega) i hi
  let e := (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv
  let T := K.comap e.toLinearMap
  have hr : Module.finrank (ZMod p) T = 1 := by
    rw [show T = K.map e.symm.toLinearMap from Submodule.comap_equiv_eq_map_symm e K,
      e.symm.finrank_map_eq, hk]
  let t := Projectivization.mk'' T hr
  have hker (b : LPSGeneratorIndex p) :
      (LinearMap.ker (Matrix.toLin' (paperMatrix i b.1))).comap e.toLinearMap =
      (lpsPrimeQuaternionKernelPoint hp h4 b).submodule := by
    rw [lpsPrimeQuaternionKernelPoint,lpsQuaternionKernelPoint_submodule]
    ext v
    change Matrix.toLin' (paperMatrix i b.1) (Matrix.toLin' C.val v) = 0 ↔ _
    rw [← Matrix.toLin'_mul_apply, hC, Matrix.toLin'_mul_apply]
    exact e.map_eq_zero_iff
  have hiff (b : LPSGeneratorIndex p) :
      LinearMap.ker (Matrix.toLin' (paperMatrix i b.1)) = K ↔ lpsPrimeQuaternionKernelPoint hp h4 b = t := by
    rw [← Projectivization.submodule_injective.eq_iff, show t.submodule = T from Projectivization.submodule_mk'' _ _,←hker]
    exact (Submodule.comap_injective_of_surjective e.surjective).eq_iff.symm
  obtain ⟨b,hb⟩ := lpsPrimeQuaternionKernelPoint_surjective hp h4 t
  exact ⟨b,(hiff b).mpr hb,fun c hc => lpsPrimeQuaternionKernelPoint_injective hp h4 ((hiff c).mp hc |>.trans hb.symm)⟩

/-- Reducing the actual p-adic integral labels gives precisely one kernel per
residue line. -/
theorem unique_padic_direction (p : ℕ) [Fact p.Prime] (h4 : p%4=1) :
    ∃ i : ℤ_[p], ∃ hi : i^2 = -1, ∀ (K : Submodule (ZMod p) (Fin 2 → ZMod p)),
      Module.finrank (ZMod p) K = 1 →
      ∃! b : LPSGeneratorIndex p, LinearMap.ker (Matrix.toLin'
        ((LPS.integerMatrixHom i hi ⟨b.1.a,b.1.b,b.1.c,b.1.d⟩).map PadicInt.toZMod)) = K := by
  obtain ⟨i,hi⟩ := LPS.padicInt_sqrt_neg_one p h4
  refine ⟨i,hi,?_⟩
  intro K hk
  let r : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have hr : (r i)^2 = -1 := by rw [←map_pow,hi]; simp
  have hM (b : LPSGeneratorIndex p) :
      (LPS.integerMatrixHom i hi ⟨b.1.a,b.1.b,b.1.c,b.1.d⟩).map r = paperMatrix (r i) b.1 := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [LPS.integerMatrixHom_apply,paperMatrix,LPS.matrixRep,Matrix.map_apply] <;> rfl
  simpa only [show PadicInt.toZMod = r from rfl,hM] using exists_unique_kernel_label p h4 (r i) hr K hk
end IntervalsTuran.OriginalProof.Section2.LPSMatrixComparison
