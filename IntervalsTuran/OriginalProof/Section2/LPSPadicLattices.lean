module
public import IntervalsTuran.OriginalProof.Section2.LPSPadicTopology
public import IntervalsTuran.OriginalProof.Section2.LPSPadicDoubleCoset
public import IntervalsTuran.OriginalProof.Section2.LPSPadicTorsion

/-! The actual p-adic LPS groups are discrete and torsion-free, and both
the full arithmetic group and its congruence subgroups act cocompactly. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.LPS1988
variable {p : ℕ} [Fact p.Prime]
namespace QuaternionCongruence

private theorem map_le_lambda_range (h4 : p%4=1) (N : Subgroup (Lambda p)) :
    N.map (lambdaPadic p h4) ≤ (lambdaPadic p h4).range := by
  rintro _ ⟨n,_,rfl⟩
  exact ⟨n,rfl⟩

/-- Every subgroup of the embedded LPS group is discrete in the p-adic topology. -/
theorem lambdaPadic_subgroup_discrete (h4 : p%4=1) (N : Subgroup (Lambda p)) :
    DiscreteTopology (N.map (lambdaPadic p h4)) := by
  let : DiscreteTopology (lambdaPadic p h4).range := lambdaPadic_discrete h4
  let e := Subgroup.inclusion (map_le_lambda_range h4 N)
  apply DiscreteTopology.of_continuous_injective (f:=e)
  · exact continuous_subtype_val.subtype_mk _
  · exact Subgroup.inclusion_injective _

/-- Finite quotients of the arithmetic group give cocompact p-adic subgroups. -/
theorem compact_quotient_by_image (h4 : p%4=1) (N : Subgroup (Lambda p)) [N.Normal]
    [Finite (Lambda p ⧸ N)] : CompactSpace (PGL(2,ℚ_[p]) ⧸ N.map (lambdaPadic p h4)) := by
  let : Finite (PadicTree.DoubleVertex p (N.map (lambdaPadic p h4))) :=
    Finite.of_equiv (Lambda p ⧸ N) (arithmeticDoubleCosetIso h4 N).toEquiv.symm
  exact PadicTree.compactSpace_quotient_of_finite_double p _

/-- In particular Λ(2) is a discrete cocompact subgroup of PGL₂(ℚ_p). -/
theorem lambdaPadic_cocompact (h4 : p%4=1) :
    CompactSpace (PGL(2,ℚ_[p]) ⧸ (lambdaPadic p h4).range) := by
  exact Eq.mp (congrArg (fun H : Subgroup PGL(2,ℚ_[p]) =>
    CompactSpace (PGL(2,ℚ_[p]) ⧸ H)) (Subgroup.map_top (lambdaPadic p h4)))
    (compact_quotient_by_image h4 (⊤ : Subgroup (Lambda p)))

end QuaternionCongruence
open QuaternionCongruence

/-- Compactness for the nonsquare branch's actual congruence lattice. -/
theorem GeneralPGL.congruence_padic_cocompact (a : GeneralPGL.Parameters p) :
    CompactSpace (PGL(2,ℚ_[p]) ⧸ (lambdaCongruenceSubgroup a.degree_nonzero a.two_lt).map
      (lambdaPadic p a.degreeModFour)) := by
  let : Finite (Lambda p ⧸ lambdaCongruenceSubgroup a.degree_nonzero a.two_lt) :=
    Finite.of_equiv _ (GeneralPGL.lambdaQuotientEquiv a).toEquiv.symm
  exact compact_quotient_by_image a.degreeModFour _

/-- Compactness for the square branch's actual congruence lattice. -/
theorem GeneralPSLAll.congruence_padic_cocompact (a : GeneralPSLAll.Parameters p) :
    CompactSpace (PGL(2,ℚ_[p]) ⧸ (lambdaCongruenceSubgroup a.degree_nonzero a.two_lt).map
      (lambdaPadic p a.degreeModFour)) := by
  let : Finite (Lambda p ⧸ lambdaCongruenceSubgroup a.degree_nonzero a.two_lt) :=
    Finite.of_equiv _ (GeneralPSLAll.lambdaQuotientEquiv a).toEquiv.symm
  exact compact_quotient_by_image a.degreeModFour _

#print axioms QuaternionCongruence.lambdaPadic_subgroup_discrete
#print axioms QuaternionCongruence.padic_subgroup_torsion_free
#print axioms QuaternionCongruence.lambdaPadic_cocompact
#print axioms GeneralPGL.congruence_padic_cocompact
#print axioms GeneralPSLAll.congruence_padic_cocompact
end IntervalsTuran.OriginalProof.Section2
