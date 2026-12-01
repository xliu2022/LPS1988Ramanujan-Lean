module
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaReduction
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumQuaternionImage
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The group quotient Λ(2)/Λ(2q) in Proposition 3.3. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2
open QuaternionCongruence QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

namespace GeneralPSLAll
theorem lambdaReduction_image_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    (lambdaReduction a.degree_nonzero a.two_lt).range =
      (Matrix.ProjectiveSpecialLinearGroup.toPGL (n:=Fin 2) (R:=ZMod a.q)).range := by
  apply SetLike.coe_injective
  exact (lambdaReduction_range a.degree_nonzero a.two_lt).trans (quaternion_image_of_representation a hb)

/-- The homomorphism induced from actual integral quaternion reduction
identifies the congruence quotient with PSL. -/
def lambdaQuotientEquiv_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    Lambda p ⧸ lambdaCongruenceSubgroup a.degree_nonzero a.two_lt ≃* PSL(2,ZMod a.q) :=
  ((QuotientGroup.quotientKerEquivRange _).trans
    (MulEquiv.subgroupCongr (lambdaReduction_image_of_representation a hb))).trans
      (MonoidHom.ofInjective Matrix.ProjectiveSpecialLinearGroup.toPGL_injective).symm
theorem lambdaQuotientEquiv_generator (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) (t : LPSGeneratorIndex p) :
    lambdaQuotientEquiv_of_representation a hb (QuotientGroup.mk
      (classOf p (generator a.degreePrime a.degreeModFour t))) = label a t := by
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  let z := classOf p (generator a.degreePrime a.degreeModFour t)
  let y := MulEquiv.subgroupCongr (lambdaReduction_image_of_representation a hb)
    (QuotientGroup.quotientKerEquivRange (lambdaReduction a.degree_nonzero a.two_lt) (QuotientGroup.mk z))
  change Matrix.ProjectiveSpecialLinearGroup.toPGL
    ((MonoidHom.ofInjective Matrix.ProjectiveSpecialLinearGroup.toPGL_injective).symm y) = _
  rw [MonoidHom.apply_ofInjective_symm,toPGL_label]
  rfl
end GeneralPSLAll

namespace GeneralPGL
theorem lambdaReduction_surjective_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    Function.Surjective (lambdaReduction a.degree_nonzero a.two_lt) := by
  apply Set.range_eq_univ.mp
  rw [lambdaReduction_range,Set.range_eq_univ]
  exact quaternion_reduction_surjective_of_representation a hb

/-- The homomorphism induced from actual integral quaternion reduction
identifies the congruence quotient with PGL. -/
def lambdaQuotientEquiv_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    Lambda p ⧸ lambdaCongruenceSubgroup a.degree_nonzero a.two_lt ≃* PGL(2,ZMod a.q) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (lambdaReduction_surjective_of_representation a hb)
theorem lambdaQuotientEquiv_generator (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) (t : LPSGeneratorIndex p) :
    lambdaQuotientEquiv_of_representation a hb (QuotientGroup.mk
      (classOf p (generator a.degreePrime a.degreeModFour t))) = label a t := rfl
end GeneralPGL

end IntervalsTuran.OriginalProof.Section2
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.lambdaQuotientEquiv_of_representation
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.lambdaQuotientEquiv_of_representation
