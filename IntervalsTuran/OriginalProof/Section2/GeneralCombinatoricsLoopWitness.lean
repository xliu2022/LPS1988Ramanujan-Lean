/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsColorCounterexample
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsCounterexampleWitnesses

/-! # The loop lost by passing to a simple graph
At the square pair (65521,5), the quaternion (11,10,130,220) reduces to a
scalar, so each vertex has a loop in the labelled construction. -/
@[expose] public section
set_option maxRecDepth 4096
open scoped MatrixGroups
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2 QEC.Coding.TannerLiftedProduct

def scalarLabel65521 : LPSGeneratorIndex 65521 :=
  indexOfCoordinates 65521 (by norm_num) ⟨11,10,130,220⟩ (by norm_num [LPSQuaternion.norm])
    (by decide) (by decide)

theorem scalarLabel65521_eq_one : GeneralPSLAll.label smallModulus65521 scalarLabel65521 = 1 := by
  have h := (GeneralPSLAll.wordProduct_eq_one_iff smallModulus65521 [scalarLabel65521]).mpr
    (by
      simp only [lpsQuaternionWordProduct_cons,lpsQuaternionWordProduct_nil,mul_one]
      change (5:ℤ)∣10 ∧ (5:ℤ)∣130 ∧ (5:ℤ)∣220
      norm_num)
  simpa only [GeneralPSLAll.wordProduct_cons,GeneralPSLAll.wordProduct_nil,mul_one] using h

theorem smallModulus_no_labelled_coloring (m : ℕ)
    (c : PSL(2,ZMod smallModulus65521.q) → Fin m) :
    ¬ (∀ x t, c x ≠ c (x*GeneralPSLAll.label smallModulus65521 t)) := by
  intro h
  have hh := h 1 scalarLabel65521
  rw [scalarLabel65521_eq_one,mul_one] at hh
  exact hh rfl

theorem smallModulus_labelled_independent_empty (s : Finset PSL(2,ZMod smallModulus65521.q))
    (h : ∀ x ∈ s, ∀ t, x*GeneralPSLAll.label smallModulus65521 t ∉ s) : s=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hh := h x hx scalarLabel65521
  rw [scalarLabel65521_eq_one,mul_one] at hh
  exact hh hx

end IntervalsTuran.LPS1988
