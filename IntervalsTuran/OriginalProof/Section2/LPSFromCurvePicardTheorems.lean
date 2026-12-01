/- The fixed-137 LPS Cayley spectral bound and generation. -/
module

public import IntervalsTuran.OriginalProof.Section2.LPSFromCurvePicardExistenceAndDegree
public import IntervalsTuran.OriginalProof.Section2.CurvePicardExistenceAndDegreeOverClosedField
public import IntervalsTuran.OriginalProof.Section2.LPSSequenceFromCayley

@[expose] public section

set_option autoImplicit false
noncomputable section


namespace IntervalsTuran.OriginalProof.Section2.LPS

theorem cayley_spectral_and_generation_from_curve_picard_theorems
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  apply cayley_spectral_and_generation_of_curve_picard_existence_and_degree q hq hq4 D
  intro A _
  letI : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  intro C c hproper hsmooth hintegral s
  exact @ModularCurve.ResidualCurve.curvePicardExistenceAndDegree_of_abelian_endomorphism_degrees
    (IsLocalRing.ResidueField A) _ _
    (@ModularCurve.ResidualCurve.abelianEndomorphismDegreeLaws_of_isAlgClosed (IsLocalRing.ResidueField A) _ _)
    C c hproper hsmooth hintegral s

/-- The original prime sequence gives a concrete family with the full zero-sum bound. -/
theorem sequence_spectral_and_generation_from_curve_picard_theorems :
    SequenceZeroSumBound ∧ SequenceGenerates ∧ Nonempty Spectral.SmoothSpectralFamily :=
  sequence_spectral_and_generation_of_cayley cayley_spectral_and_generation_from_curve_picard_theorems

end IntervalsTuran.OriginalProof.Section2.LPS
#print axioms IntervalsTuran.OriginalProof.Section2.LPS.cayley_spectral_and_generation_from_curve_picard_theorems

#print axioms IntervalsTuran.OriginalProof.Section2.LPS.sequence_spectral_and_generation_from_curve_picard_theorems
