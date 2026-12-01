module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsHoffman
public import IntervalsTuran.OriginalProof.Section2.LPSGirthExponent
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaper

@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll

/-- The actual p=5 family has an independence saving with its actual girth in
the exponent. -/
theorem independence_actual_girth (a : Parameters 5) (hsize : 2*5 < a.q^2) :
    ((simpleGraph a).indepNum:ℝ) ≤ (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*((simpleGraph a).girth:ℝ))) := by
  apply actual_girth_independence_of_hoffman a hsize
  simpa only [Nat.cast_ofNat,show (5:ℝ)+1=6 by norm_num] using
    hoffman_of_representation a hsize (representation_estimate a)

/-- The preceding quantitative actual-girth conclusion occurs on LPS graphs
of unbounded girth and with unbounded modulus. -/
theorem unbounded_actual_girth_independence (g B : ℕ) : ∃ (a : Parameters 5),
    B < a.q ∧ g ≤ (simpleGraph a).girth ∧
    ((simpleGraph a).indepNum:ℝ) ≤ (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*((simpleGraph a).girth:ℝ))) := by
  obtain ⟨t,ht⟩ := QEC.Coding.TannerLiftedProduct.exists_lpsResiduePrime_gt
    (by decide : Nat.Prime 5) (by decide : 5%4=1) (B+5^g+10)
  let a := ofResiduePrime t
  change B+5^g+10 < a.q at ht
  have hq := Nat.le_self_pow (by decide : 2≠0) a.q
  have hten : 10 ≤ B+5^g+10 := Nat.le_add_left _ _
  have hB : B ≤ B+5^g+10 := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hpow : 5^g ≤ B+5^g+10 := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hsize : 2*5<a.q^2 := (hten.trans_lt ht).trans_le hq
  have ha := (cayley a).simpleGraph_not_isAcyclic (by rw [cayley_valency a hsize]; decide)
  refine ⟨a,hB.trans_lt ht,?_,independence_actual_girth a hsize⟩
  by_contra! h
  have hh := Nat.pow_le_pow_right (by decide : 0<5) h.le
  have hc := girth_pow_of_not_acyclic a ha
  omega
end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
