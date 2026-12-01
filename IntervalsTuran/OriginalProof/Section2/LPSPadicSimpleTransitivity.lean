/- The simply transitive free arithmetic subgroup of the p-adic projective group. -/
module
public import IntervalsTuran.OriginalProof.Section2.LPSPadicTreeOrbit
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open IntervalsTuran.LPS1988
variable {p : ℕ} [Fact p.Prime]

/-- There is exactly one arithmetic element carrying any specified lattice vertex to any other. -/
theorem lambdaPadic_simply_transitive (h4 : p%4=1) (x y : PadicTree.Vertex p) :
    ∃! g : Lambda p, lambdaPadic p h4 g • x = y := by
  let e := lambdaPadicTreeIso h4
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  have he (g h : Lambda p) : lambdaPadic p h4 g • e h = e (g*h) := by
    simp [e,mul_smul]
  refine ⟨v*u⁻¹,?_,?_⟩
  · change lambdaPadic p h4 _ • e u = e v
    rw [he,inv_mul_cancel_right]
  intro w hw
  change lambdaPadic p h4 w • e u = e v at hw
  rw [he] at hw
  exact eq_mul_inv_of_mul_eq (e.injective hw)

/-- The embedded quaternion group inherits strong torsion-freeness from its free presentation. -/
theorem lambdaPadic_range_torsionFree (h4 : p%4=1) :
    IsMulTorsionFree (lambdaPadic p h4).range := by
  let E := (freeGroupEquiv (Fact.out : p.Prime) h4).trans
    (MonoidHom.ofInjective (lambdaPadic_injective h4))
  constructor
  intro n hn x y h
  apply E.symm.injective
  apply (pow_left_injective (M := FreeGroup (BasisLetter (Fact.out : p.Prime))) hn)
  simpa only [map_pow] using congrArg E.symm h

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
#print axioms IntervalsTuran.OriginalProof.Section2.QuaternionCongruence.lambdaPadic_simply_transitive
#print axioms IntervalsTuran.OriginalProof.Section2.QuaternionCongruence.lambdaPadic_range_torsionFree
