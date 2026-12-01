module
public import IntervalsTuran.OriginalProof.Section2.LPSPadicStabilizer
public import IntervalsTuran.OriginalProof.Section2.PadicDoubleCosetOrbit
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix

/-! The compact open subgroup of PGL₂(ℚ_p), discreteness of the embedded
arithmetic group, and compactness of a quotient with finitely many double cosets. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.LPS1988.PadicTree
variable (p : ℕ) [Fact p.Prime]

/-- Quotient topology on the p-adic projective linear group. -/
instance : TopologicalSpace PGL(2,ℚ_[p]) :=
  inferInstanceAs (TopologicalSpace (GL (Fin 2) ℚ_[p] ⧸ Subgroup.center _))

instance : IsTopologicalGroup PGL(2,ℚ_[p]) :=
  inferInstanceAs (IsTopologicalGroup (GL (Fin 2) ℚ_[p] ⧸ Subgroup.center _))

private def inclusionGL : GL (Fin 2) ℤ_[p] →* GL (Fin 2) ℚ_[p] :=
  Matrix.GeneralLinearGroup.map (PadicInt.subring p).subtype

private theorem gl_mem_range (g : GL (Fin 2) ℚ_[p]) :
    g ∈ (inclusionGL p).range ↔ (∀ i j, ‖g.val i j‖≤1) ∧ (∀ i j, ‖g.inv i j‖≤1) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨fun i j => (u.val i j).property,fun i j => (u.inv i j).property⟩
  · rintro ⟨hf,hb⟩
    let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := Matrix.of (fun i j => ⟨g.val i j,hf i j⟩)
    let B : Matrix (Fin 2) (Fin 2) ℤ_[p] := Matrix.of (fun i j => ⟨g.inv i j,hb i j⟩)
    let f := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m:=Fin 2)
    have hinj : Function.Injective f := by
      intro M N h
      apply Matrix.ext
      intro i j
      exact Subtype.ext (congrArg (fun m => m i j) h)
    have ha : f A = g.val := rfl
    have hb : f B = g.inv := rfl
    have hab : A*B=1 := hinj (by rw [map_mul,ha,hb,map_one]; exact g.val_inv)
    have hba : B*A=1 := hinj (by rw [map_mul,hb,ha,map_one]; exact g.inv_val)
    exact ⟨⟨A,B,hab,hba⟩,Units.ext ha⟩

private theorem isOpen_integralGL : IsOpen ((inclusionGL p).range : Set (GL (Fin 2) ℚ_[p])) := by
  have hopen : IsOpen {y : ℚ_[p] | ‖y‖ ≤ 1} := by
    simpa only [Metric.closedBall,dist_eq_norm_sub,sub_zero] using
      IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
  have hset : ((inclusionGL p).range : Set (GL (Fin 2) ℚ_[p])) =
      (⋂ i, ⋂ j, {g : GL (Fin 2) ℚ_[p] | ‖g.val i j‖≤1}) ∩
        (⋂ i, ⋂ j, {g : GL (Fin 2) ℚ_[p] | ‖g.inv i j‖≤1}) := by
    ext g
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    exact gl_mem_range p g
  rw [hset]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    hopen.preimage (Units.continuous_val.matrix_elem i j)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hopen.preimage (Units.continuous_coe_inv.matrix_elem i j))

private theorem continuous_integralGL : Continuous (inclusionGL p) := by
  let f := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m:=Fin 2)
  have hf : Continuous f := continuous_matrix fun i j =>
    PadicInt.isOpenEmbedding_coe.continuous.comp (continuous_apply_apply i j)
  exact hf.units_map f.toMonoidHom

/-- The stabilizer of the standard homothety class is open. -/
theorem isOpen_integralProjective : IsOpen (integralProjective p : Set PGL(2,ℚ_[p])) := by
  rw [integralProjective_eq_range]
  change IsOpen (Set.range (Matrix.ProjGenLinGroup.mk ∘ inclusionGL p))
  rw [Set.range_comp]
  exact QuotientGroup.isOpenMap_coe _ (isOpen_integralGL p)

/-- The standard stabilizer is compact in the quotient p-adic topology. -/
theorem isCompact_integralProjective : IsCompact (integralProjective p : Set PGL(2,ℚ_[p])) := by
  rw [integralProjective_eq_range]
  change IsCompact (Set.range (Matrix.ProjGenLinGroup.mk ∘ inclusionGL p))
  let _ : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  apply isCompact_range
  exact (QuotientGroup.continuous_mk (N:=Subgroup.center (GL (Fin 2) ℚ_[p]))).comp (continuous_integralGL p)

/-- Finite double-coset space with respect to PGL₂(ℤ_p) gives a compact
homogeneous quotient. The proof covers it by finitely many translates
of the compact standard stabilizer. -/
theorem compactSpace_quotient_of_finite_double (H : Subgroup PGL(2,ℚ_[p]))
    [Finite (DoubleVertex p H)] : CompactSpace (PGL(2,ℚ_[p]) ⧸ H) := by
  let K := integralProjective p
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_integralProjective p)
  let cover (s : DoubleVertex p H) (k : K) : PGL(2,ℚ_[p]) ⧸ H :=
    QuotientGroup.mk ((k:PGL(2,ℚ_[p]))*s.out⁻¹)
  have hcover : (⋃ s, Set.range (cover s)) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    let s : DoubleVertex p H := DoubleCoset.mk H K g⁻¹
    have he : DoubleCoset.mk H K s.out = DoubleCoset.mk H K g⁻¹ := Quotient.out_eq s
    obtain ⟨h,hh,k,hk,he⟩ := DoubleCoset.eq.mp he
    refine Set.mem_iUnion.mpr ⟨s,⟨⟨k⁻¹,K.inv_mem hk⟩,?_⟩⟩
    change QuotientGroup.mk (k⁻¹*s.out⁻¹) = (QuotientGroup.mk g : PGL(2,ℚ_[p]) ⧸ H)
    have eg : g=k⁻¹*s.out⁻¹*h⁻¹ := by simpa [mul_assoc] using congrArg Inv.inv he
    rw [eg,QuotientGroup.mk_mul_of_mem _ (H.inv_mem hh)]
  constructor
  rw [← hcover]
  exact isCompact_iUnion fun s => isCompact_range
    ((QuotientGroup.continuous_mk (N:=H)).comp (continuous_subtype_val.mul_const s.out⁻¹))

end IntervalsTuran.LPS1988.PadicTree

namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open IntervalsTuran.LPS1988
variable {p : ℕ} [Fact p.Prime]

/-- The p-adic image of Λ(2), with its induced subgroup topology, is discrete. -/
theorem lambdaPadic_discrete (h4 : p%4=1) : DiscreteTopology (lambdaPadic p h4).range := by
  apply discreteTopology_of_isOpen_singleton_one
  have he : ({1} : Set (lambdaPadic p h4).range) =
      Subtype.val ⁻¹' (PadicTree.integralProjective p : Set PGL(2,ℚ_[p])) := by
    ext x
    obtain ⟨g,hg⟩ := x.property
    change x=1 ↔ x.val ∈ PadicTree.integralProjective p
    rw [← hg,lambdaPadic_mem_integral_iff]
    exact ⟨fun h => lambdaPadic_injective h4 (hg.trans ((congrArg Subtype.val h).trans (map_one _).symm)),
      fun h => Subtype.ext (hg.symm.trans (h ▸ map_one _))⟩
  rw [he]
  exact (PadicTree.isOpen_integralProjective p).preimage continuous_subtype_val

#print axioms lambdaPadic_discrete
end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
