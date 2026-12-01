module
public import IntervalsTuran.OriginalProof.Section2.LPSPrescribedExponent
public import IntervalsTuran.OriginalProof.Section2.LPSSmallPrescribedGirth
/-! The exact prescribed-girth independence exponent in the introduction. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2.GeneralPSLAll

theorem prescribed_independence_exponent (g : ℕ) (hg : 0 < g) :
    ∃ (p : ℕ) (a : Parameters p), g ≤ (simpleGraph a).girth ∧
    ((simpleGraph a).indepNum : ℝ) ≤ (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*(g:ℝ))) := by
  by_cases hs : g≤4
  · exact prescribed_independence_exponent_small g hg hs
  obtain ⟨p,a,_,_,_,he⟩ := prescribed_independence_exponent_large (by omega : 5≤g) 0
  exact ⟨p,a,he⟩

/-- All prescribed g≥2 have an ordinary (p+1)-regular LPS simple graph
meeting the stated quantitative bound. -/
theorem regular_prescribed_independence_exponent (g : ℕ) (hg : 2 ≤ g) :
    ∃ (p : ℕ) (a : Parameters p), (simpleGraph a).IsRegularOfDegree (p+1) ∧
    g ≤ (simpleGraph a).girth ∧
    ((simpleGraph a).indepNum : ℝ) ≤ (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*(g:ℝ))) := by
  by_cases hs : g≤3
  · exact ⟨61,girthTwoParameters,small_girth_two_three g hg hs⟩
  by_cases h4 : g=4
  · subst g
    exact ⟨61,girthFourParameters,by simpa using small_girth_four⟩
  obtain ⟨p,a,_,_,he⟩ := prescribed_independence_exponent_large (by omega : 5≤g) 0
  exact ⟨p,a,he⟩

end IntervalsTuran.LPS1988
