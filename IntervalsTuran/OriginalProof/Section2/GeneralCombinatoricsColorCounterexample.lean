/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLGraph
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatorics

/-! # A small modulus obstruction for ordinary independent sets and colorings
The underlying simple graph for the permitted square pair (65521,5) has 60
vertices. Its nonempty independent sets and its 60-coloring already contradict
the two stated estimates when applied without a size hypothesis. -/
@[expose] public section
set_option maxRecDepth 4096
open scoped MatrixGroups
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2.GeneralPSLAll

def smallModulus65521 : Parameters 65521 where
  degreePrime := by norm_num
  degreeModFour := by decide
  q := 5
  prime := by decide
  modFour := by decide
  residue := by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hone : ((65521 : ℕ) : ZMod 5) = 1 := by decide
    apply (legendreSym.eq_one_iff' 5 (a := 65521) (by simpa only [hone] using (one_ne_zero : (1 : ZMod 5) ≠ 0))).mpr
    exact ⟨1, by simpa only [mul_one] using hone⟩

/-- Neither independence nor chromatic number of the underlying ordinary
simple graph obeys the printed formula at this pair of primes. -/
theorem smallModulus_printed_independence_and_color_false :
    ¬ (((simpleGraph smallModulus65521).indepNum : ℝ) ≤ 2 * Real.sqrt 65521 / 65522 * 60) ∧
    ¬ (65522 / (2 * Real.sqrt 65521) ≤ ((simpleGraph smallModulus65521).chromaticNumber.toNat : ℝ)) := by
  let G := simpleGraph smallModulus65521
  have hcard : Fintype.card PSL(2,ZMod smallModulus65521.q) = 60 := by
    trans (cayley smallModulus65521).order
    · rfl
    · rw [cayley_order]; rfl
  let oneVertex : Finset PSL(2,ZMod smallModulus65521.q) := {1}
  have hi : G.IsIndepSet (oneVertex : Set _) := by
    simp [oneVertex,SimpleGraph.isIndepSet_iff]
  have hInd : 1 ≤ G.indepNum := by simpa [oneVertex] using hi.card_le_indepNum
  have hχ : G.chromaticNumber.toNat ≤ 60 := by
    have h := G.chromaticNumber_le_card
    rw [hcard] at h
    exact ENat.toNat_le_toNat h (by simp)
  have hrt : Real.sqrt 65521 < 256 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 256)).mpr
    norm_num
  have hθ : (0:ℝ) < 2 * Real.sqrt 65521 := by positivity
  constructor
  · intro h
    have hlo : (1:ℝ) ≤ G.indepNum := by exact_mod_cast hInd
    change (G.indepNum : ℝ) ≤ _ at h
    linarith
  · intro h
    change _ ≤ (G.chromaticNumber.toNat : ℝ) at h
    have hhi : (G.chromaticNumber.toNat : ℝ) ≤ 60 := by exact_mod_cast hχ
    have hz := (div_le_iff₀ hθ).mp (h.trans hhi)
    linarith
end IntervalsTuran.LPS1988
