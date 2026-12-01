module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaper
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumLambdaQuotient
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLPerfect
public import IntervalsTuran.OriginalProof.Section2.GeneralPGLDiameterLower
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumCompositeCongruence

/-! LPS Proposition 3.3 and its congruence-quotient corollary. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2
open QuaternionCongruence
variable {p : ℕ}

namespace GeneralPSLAll
theorem quaternionReduction_surjective (a : Parameters p) :
    Function.Surjective (quaternionReduction a) :=
  quaternionReduction_surjective_of_representation a (representation_estimate a)

theorem quaternion_image (a : Parameters p) :
    Set.range (reduction a.degree_nonzero) =
      ↑((Matrix.ProjectiveSpecialLinearGroup.toPGL (n:=Fin 2) (R:=ZMod a.q)).range) :=
  quaternion_image_of_representation a (representation_estimate a)

/-- The quotient by projective congruence is the full PSL. -/
def congruenceQuotientEquiv (a : Parameters p) :
    (Con.ker (quaternionReduction a)).Quotient ≃* PSL(2,ZMod a.q) :=
  Con.quotientKerEquivOfSurjective _ (quaternionReduction_surjective a)

theorem quaternionReduction_eq_one_iff (a : Parameters p) (t : integralMonoid p) :
    quaternionReduction a t = 1 ↔
      (2*a.q:ℤ) ∣ t.val.b ∧ (2*a.q:ℤ) ∣ t.val.c ∧ (2*a.q:ℤ) ∣ t.val.d := by
  rw [← Matrix.ProjectiveSpecialLinearGroup.toPGL_injective.eq_iff,
    quaternionReduction_toPGL,map_one]
  exact reduction_eq_one_iff_congruence a.degree_nonzero a.two_lt t

theorem no_label_bicoloring (a : Parameters p) :
    ¬ ∃ c : PSL(2,ZMod a.q) → Fin 2, ∀ x t, c x ≠ c (x*label a t) :=
  no_label_bicoloring_of_representation a (representation_estimate a)

theorem not_bipartite (a : Parameters p) : ¬ (simpleGraph a).IsBipartite :=
  not_bipartite_all_of_representation a (representation_estimate a)

/-- The original arithmetic group quotient Λ(2)/Λ(2q) is the projective group in Proposition 3.3. -/
def lambdaQuotientEquiv (a : Parameters p) :
    Lambda p ⧸ lambdaCongruenceSubgroup a.degree_nonzero a.two_lt ≃* PSL(2,ZMod a.q) :=
  lambdaQuotientEquiv_of_representation a (representation_estimate a)

theorem simpleGraph_connected (a : Parameters p) : (simpleGraph a).Connected :=
  simpleGraph_connected_of_representation a (representation_estimate a)

theorem simpleGraph_girth_lower_bound_all (a : Parameters p) :
    2*Real.log (a.q:ℝ)/Real.log (p:ℝ) ≤ ((simpleGraph a).girth:ℝ) :=
  simpleGraph_girth_lower_bound_all_of_representation a (representation_estimate a)

theorem moore_diameter_bound (a : Parameters p) :
    (p-1)*(cayley a).order+2 ≤ (p+1)*p^(simpleGraph a).diam :=
  moore_diameter_bound_of_connected a (simpleGraph_connected a)

end GeneralPSLAll
namespace GeneralPGL
theorem quaternion_reduction_surjective (a : Parameters p) :
    Function.Surjective (reduction a.degree_nonzero) :=
  quaternion_reduction_surjective_of_representation a (representation_estimate a)

/-- The quotient by projective congruence is the full PGL. -/
def congruenceQuotientEquiv (a : Parameters p) :
    (Con.ker (reduction a.degree_nonzero)).Quotient ≃* PGL(2,ZMod a.q) :=
  Con.quotientKerEquivOfSurjective _ (quaternion_reduction_surjective a)

/-- The original arithmetic group quotient Λ(2)/Λ(2q) is the projective group in Proposition 3.3. -/
def lambdaQuotientEquiv (a : Parameters p) :
    Lambda p ⧸ lambdaCongruenceSubgroup a.degree_nonzero a.two_lt ≃* PGL(2,ZMod a.q) :=
  lambdaQuotientEquiv_of_representation a (representation_estimate a)

theorem simpleGraph_connected (a : Parameters p) : (simpleGraph a).Connected :=
  simpleGraph_connected_of_representation a (representation_estimate a)

theorem log_order_le_diameter (a : Parameters p) :
    Real.log ((cayley a).order : ℝ)/Real.log (p:ℝ) ≤ ((simpleGraph a).diam:ℝ) :=
  log_order_le_diameter_of_connected a (simpleGraph_connected a)

end GeneralPGL
end IntervalsTuran.OriginalProof.Section2
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.quaternion_image
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.quaternion_reduction_surjective
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.congruenceQuotientEquiv
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.congruenceQuotientEquiv
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.lambdaQuotientEquiv
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.lambdaQuotientEquiv
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.simpleGraph_connected
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.simpleGraph_connected
