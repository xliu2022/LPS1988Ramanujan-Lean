/- Double cosets as genuine orbit quotients of the p-adic lattice tree. -/
module
public import IntervalsTuran.OriginalProof.Section2.PadicBruhatTits
public import Mathlib.GroupTheory.DoubleCoset

@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.LPS1988.PadicTree

variable (p : ℕ) [Fact p.Prime] (H : Subgroup PGL(2,ℚ_[p]))

abbrev DoubleVertex := DoubleCoset.Quotient (H : Set PGL(2,ℚ_[p])) (integralProjective p)

theorem doubleCoset_eq_iff_vertex_orbits (a b : PGL(2,ℚ_[p])) :
    DoubleCoset.mk H (integralProjective p) a = DoubleCoset.mk H (integralProjective p) b ↔
    (Quotient.mk'' (a • standard p) : MulAction.orbitRel.Quotient H (Vertex p)) =
      Quotient.mk'' (b • standard p) := by
  rw [DoubleCoset.eq,eq_comm (a := Quotient.mk'' (a • standard p))]
  change _ ↔ Quotient.mk (MulAction.orbitRel H (Vertex p)) (b • standard p) = Quotient.mk _ (a • standard p)
  rw [Quotient.eq]
  change _ ↔ ∃ h : H, h • (a • standard p) = b • standard p
  constructor
  · rintro ⟨u,hu,k,hk,rfl⟩
    have hfix : k • standard p = standard p :=
      MulAction.mem_stabilizer_iff.mp ((stabilizer_standard p).symm ▸ hk)
    exact ⟨⟨u,hu⟩,by simp only [mul_smul,hfix]; rfl⟩
  · rintro ⟨h,hh⟩
    have hh' : ((h:PGL(2,ℚ_[p]))*a) • standard p = b • standard p := by
      rw [mul_smul]
      exact hh
    refine ⟨h,h.property,((h:PGL(2,ℚ_[p]))*a)⁻¹*b,?_,(mul_inv_cancel_left _ _).symm⟩
    rw [← stabilizer_standard,MulAction.mem_stabilizer_iff,mul_smul,← hh',inv_smul_smul]

/-- A double-coset representative acts on the standard lattice before taking its left H-orbit. -/
def doubleCosetToOrbit : DoubleVertex p H → MulAction.orbitRel.Quotient H (Vertex p) :=
  Quotient.lift (fun a : PGL(2,ℚ_[p]) => Quotient.mk'' (a • standard p)) fun a b h =>
    (doubleCoset_eq_iff_vertex_orbits p H a b).mp (DoubleCoset.eq''.mpr h)

def doubleCosetEquivOrbit : DoubleVertex p H ≃ MulAction.orbitRel.Quotient H (Vertex p) :=
  Equiv.ofBijective (doubleCosetToOrbit p H) ⟨by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact (doubleCoset_eq_iff_vertex_orbits p H a b).mpr, by
    intro x
    induction x using Quotient.inductionOn' with
    | h x =>
      obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq PGL(2,ℚ_[p]) (standard p) x
      exact ⟨DoubleCoset.mk H (integralProjective p) g,rfl⟩⟩

@[simp] theorem doubleCosetEquivOrbit_mk (g : PGL(2,ℚ_[p])) :
    doubleCosetEquivOrbit p H (DoubleCoset.mk H (integralProjective p) g) =
      Quotient.mk'' (g • standard p) := rfl

/-- Project a lattice vertex to its arithmetic double coset. -/
def toDoubleVertex (x : Vertex p) : DoubleVertex p H :=
  (doubleCosetEquivOrbit p H).symm (Quotient.mk'' x)

@[simp] theorem toDoubleVertex_smul_standard (g : PGL(2,ℚ_[p])) :
    toDoubleVertex p H (g • standard p) = DoubleCoset.mk H (integralProjective p) g :=
  (doubleCosetEquivOrbit p H).symm_apply_apply (DoubleCoset.mk H (integralProjective p) g)

/-- Adjacency of distinct double cosets is witnessed by neighboring lattice representatives. -/
def doubleCosetGraph : SimpleGraph (DoubleVertex p H) :=
  (BruhatTits.BTgraph (R := PadicInt.subring p)).map (toDoubleVertex p H)

def doubleCosetOrbitGraphIso :
    doubleCosetGraph p H ≃g (BruhatTits.BTgraph (R := PadicInt.subring p)).map
      (Quotient.mk'' : Vertex p → MulAction.orbitRel.Quotient H (Vertex p)) where
  toEquiv := doubleCosetEquivOrbit p H
  map_rel_iff' := by
    intro x y
    simp only [doubleCosetGraph,SimpleGraph.map_adj']
    constructor
    · rintro ⟨hne,u,v,ha,hu,hv⟩
      exact ⟨fun h => hne (congrArg _ h),u,v,ha,((doubleCosetEquivOrbit p H).symm_apply_eq).mpr hu,
        ((doubleCosetEquivOrbit p H).symm_apply_eq).mpr hv⟩
    · rintro ⟨hne,u,v,ha,hu,hv⟩
      exact ⟨fun h => hne ((doubleCosetEquivOrbit p H).injective h),u,v,ha,((doubleCosetEquivOrbit p H).symm_apply_eq).mp hu,
        ((doubleCosetEquivOrbit p H).symm_apply_eq).mp hv⟩

end IntervalsTuran.LPS1988.PadicTree
