module
public import IntervalsTuran.OriginalProof.Section2.LPSPadicEmbedding
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaFree
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Torsion-freeness of the discrete arithmetic groups in the local model. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
variable {p : ℕ} [Fact p.Prime]

theorem lambda_torsion_free (h4 : p%4=1) : IsMulTorsionFree (Lambda p) :=
  (freeGroupEquiv (Fact.out : p.Prime) h4).symm.injective.isMulTorsionFree
    (freeGroupEquiv (Fact.out : p.Prime) h4).symm.toMonoidHom

/-- This applies in particular to the projective congruence subgroup on the
left of each arithmetic double quotient. -/
theorem padic_subgroup_torsion_free (h4 : p%4=1) (N : Subgroup (Lambda p)) :
    IsMulTorsionFree (N.map (lambdaPadic p h4)) := by
  letI := lambda_torsion_free h4
  letI : IsMulTorsionFree N := Subtype.val_injective.isMulTorsionFree N.subtype
  let e := N.equivMapOfInjective (lambdaPadic p h4) (lambdaPadic_injective h4)
  exact e.symm.injective.isMulTorsionFree e.symm.toMonoidHom

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
