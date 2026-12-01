module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsPrescribedGirth
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrum

@[expose] public section
open scoped MatrixGroups
open Filter
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll

/-- The quantitative assertion for every sufficiently large prescribed girth,
from the proved arithmetic and spectral theorems. -/
theorem prescribed_girth :
    ∀ᶠ g : ℕ in atTop, ∃ a : Parameters 5,
      (simpleGraph a).IsRegularOfDegree 6 ∧ g ≤ (simpleGraph a).girth ∧
      ((simpleGraph a).indepNum : ℝ) ≤ (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*(g:ℝ))) := by
  apply prescribed_girth_of_representation
  intro a
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact GeneralLPS.representation_deviation_bound 5 a.q a.degreeModFour a.modFour (quotient a).distinct

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.prescribed_girth
