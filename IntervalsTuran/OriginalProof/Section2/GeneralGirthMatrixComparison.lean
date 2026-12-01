/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.LPSMatrix
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSQuaternionReduction

/-! # Exact comparison with the matrices in LPS (1988), equation (2.1)

One invertible matrix intertwines the effective splitting and the original
splitting for every integer quaternion simultaneously.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.LPSMatrixComparison
open QEC.Coding.TannerLiftedProduct

/-- Equation (2.1), with the square root of -1 used in the paper. -/
def paperMatrix {q : ℕ} (i : ZMod q) (t : LPSQuaternion) :
    Matrix (Fin 2) (Fin 2) (ZMod q) :=
  LPS.matrixRep i ⟨t.a,t.b,t.c,t.d⟩

/-- The effective splitting gives matrices simultaneously conjugate to (2.1). -/
theorem simultaneous_conjugacy (q : ℕ) [Fact q.Prime] (hq : 2 < q)
    (i : ZMod q) (hi : i^2 = -1) :
    ∃ C : GL (Fin 2) (ZMod q), ∀ t : LPSQuaternion,
      paperMatrix i t * C.val = C.val * lpsQuaternionMatrix q t := by
  let x := lpsResidueX q
  let y := lpsResidueY q
  have hxy : x^2 + y^2 + 1 = 0 := lpsResidueX_sq_add_lpsResidueY_sq_add_one q
  have h2 : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq
  have hi0 : i ≠ 0 := by intro h; simp [h] at hi
  by_cases hz : x+i = 0
  · have hx : x = -i := by linear_combination hz
    have hy2 : y^2 = 0 := by rw [hx] at hxy; linear_combination hxy-hi
    have hy : y = 0 := sq_eq_zero_iff.mp hy2
    let C : Matrix (Fin 2) (Fin 2) (ZMod q) := !![0,1;-1,0]
    refine ⟨Matrix.GeneralLinearGroup.mk'' C (by simp [C,Matrix.det_fin_two]),?_⟩
    intro t
    change paperMatrix i t * C = C * lpsQuaternionMatrix q t
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [C,paperMatrix,LPS.matrixRep,lpsQuaternionMatrix,Matrix.mul_apply,Fin.sum_univ_two,
        show lpsResidueX q = -i from hx,show lpsResidueY q = 0 from hy] <;> ring
  · let C : Matrix (Fin 2) (Fin 2) (ZMod q) := !![x+i,-y;y,x+i]
    have hdet : C.det = 2*i*(x+i) := by
      simp [C,Matrix.det_fin_two]
      linear_combination hxy-hi
    refine ⟨Matrix.GeneralLinearGroup.mk'' C (isUnit_iff_ne_zero.mpr
      (by rw [hdet]; exact mul_ne_zero (mul_ne_zero h2 hi0) hz)),?_⟩
    intro t
    change paperMatrix i t * C = C * lpsQuaternionMatrix q t
    have hrel : x^2+y^2-i^2 = 0 := by linear_combination hxy-hi
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [C,paperMatrix,LPS.matrixRep,lpsQuaternionMatrix,Matrix.mul_apply,Fin.sum_univ_two,
        show lpsResidueX q = x from rfl, show lpsResidueY q = y from rfl] <;>
      first | linear_combination -(t.b : ZMod q) * hrel
            | linear_combination -(t.d : ZMod q) * hrel
            | linear_combination (t.b : ZMod q) * hrel

/-- The original formula (2.1) as an invertible matrix at a prime away from its norm. -/
def paperGL (q : ℕ) [Fact q.Prime] (i : ZMod q) (hi : i^2 = -1)
    (t : lpsQuaternionAwaySubmonoid q) : GL (Fin 2) (ZMod q) :=
  Matrix.GeneralLinearGroup.mk'' (paperMatrix i t.val) (by
    have hd : (paperMatrix i t.val).det = (t.val.norm : ZMod q) := by
      rw [paperMatrix,LPS.det_matrixRep i hi,Quaternion.normSq_def']
      simp [LPSQuaternion.norm]
    rw [hd]
    exact t.property)

/-- The same conjugating element identifies every projective label with the matrix in (2.1). -/
theorem simultaneous_projective_conjugacy (q : ℕ) [Fact q.Prime] (hq : 2 < q)
    (i : ZMod q) (hi : i^2 = -1) :
    ∃ c : PGL(2, ZMod q), ∀ t : lpsQuaternionAwaySubmonoid q,
      Matrix.ProjGenLinGroup.mk (paperGL q i hi t) = c * lpsQuaternionAwayPGL q t * c⁻¹ := by
  obtain ⟨C,hC⟩ := simultaneous_conjugacy q hq i hi
  refine ⟨Matrix.ProjGenLinGroup.mk C, ?_⟩
  intro t
  have hg : paperGL q i hi t * C = C * lpsQuaternionAwayGL q t := by
    apply Units.ext
    exact hC t.val
  apply (eq_mul_inv_iff_mul_eq).mpr
  simpa only [map_mul, lpsQuaternionAwayPGL_apply] using congrArg Matrix.ProjGenLinGroup.mk hg

/-- For every paper modulus one can choose the square root in (2.1) and the
same projective change of basis for all integral quaternion representatives. -/
theorem exists_paper_splitting (q : ℕ) [Fact q.Prime] (h4 : q%4=1) :
    ∃ i : ZMod q, ∃ hi : i^2 = -1, ∃ c : PGL(2,ZMod q),
      ∀ t : lpsQuaternionAwaySubmonoid q,
        Matrix.ProjGenLinGroup.mk (paperGL q i hi t) = c*lpsQuaternionAwayPGL q t*c⁻¹ := by
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=q)).mpr (by omega : q%4 ≠ 3)
  have hs : i^2 = -1 := by simpa [pow_two] using hi.symm
  have hprime := (Fact.out : q.Prime).two_le
  exact ⟨i,hs,simultaneous_projective_conjugacy q (by omega) i hs⟩

end IntervalsTuran.OriginalProof.Section2.LPSMatrixComparison
