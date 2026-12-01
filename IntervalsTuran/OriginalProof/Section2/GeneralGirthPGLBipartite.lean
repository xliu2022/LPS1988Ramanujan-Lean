/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLGraph

/-! # The quadratic character of the determinant gives the LPS bipartition -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.GeneralPGL
open QEC.Coding.TannerLiftedProduct

def glCharacter (q : ℕ) [Fact q.Prime] : GL (Fin 2) (ZMod q) →* ℤ where
  toFun g := quadraticChar (ZMod q) (Matrix.GeneralLinearGroup.det g).val
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, Units.val_mul, map_mul]

/-- The determinant's square class is unchanged by scalar multiplication in dimension two. -/
def determinantCharacter (q : ℕ) [Fact q.Prime] : PGL(2, ZMod q) →* ℤ :=
  Matrix.ProjGenLinGroup.lift (glCharacter q) (by
    ext u
    change quadraticChar (ZMod q) (Matrix.scalar (Fin 2) (u : ZMod q)).det = 1
    rw [Matrix.det_fin_two]
    simpa [Matrix.scalar, pow_two] using quadraticChar_sq_one' u.ne_zero)

theorem determinantCharacter_sq (q : ℕ) [Fact q.Prime] (x : PGL(2, ZMod q)) :
    determinantCharacter q x ^ 2 = 1 := by
  induction x using Matrix.ProjGenLinGroup.induction_on with
  | mk g => exact quadraticChar_sq_one (Matrix.GeneralLinearGroup.det g).ne_zero

theorem determinantCharacter_label {p : ℕ} (a : Parameters p) (t : LPSGeneratorIndex p) :
    determinantCharacter a.q (label a t) = -1 := by
  change quadraticChar (ZMod a.q) (lpsQuaternionMatrix a.q t.1).det = -1
  rw [det_lpsQuaternionMatrix, norm_eq_of_mem_lpsQuaternionShell a.degreePrime.pos t.2]
  exact a.nonresidue

theorem simpleGraph_bipartite {p : ℕ} (a : Parameters p) : (simpleGraph a).IsBipartite := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun u => if determinantCharacter a.q u = 1 then (0 : Fin 2) else 1) ?_⟩
  intro u v huv
  obtain ⟨t, ht⟩ := (simpleGraph_adj_iff_exists_generator a u v).mp huv
  have hv : v = u * label a t := by rw [ht, mul_inv_cancel_left]
  have hcolor : determinantCharacter a.q v = -determinantCharacter a.q u := by
    rw [hv, map_mul, determinantCharacter_label, mul_neg_one]
  rcases sq_eq_one_iff.mp (determinantCharacter_sq a.q u) with hu | hu <;> simp [hcolor,hu]

end IntervalsTuran.OriginalProof.Section2.GeneralPGL
