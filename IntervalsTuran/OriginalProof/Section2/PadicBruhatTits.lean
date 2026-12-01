/- The homogeneous tree in the p-adic interpretation on p. 263 of LPS. -/
module
public import IntervalsTuran.OriginalProof.Vendor.BruhatTits.Graph.Tree
public import IntervalsTuran.OriginalProof.Vendor.BruhatTits.Graph.Regular
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section
noncomputable section
open scoped MatrixGroups
open BruhatTits Matrix
namespace IntervalsTuran.LPS1988.PadicTree

variable (p : ℕ) [Fact p.Prime]

instance : IsDiscreteValuationRing (PadicInt.subring p) := inferInstanceAs (IsDiscreteValuationRing ℤ_[p])
instance : IsFractionRing (PadicInt.subring p) ℚ_[p] := inferInstanceAs (IsFractionRing ℤ_[p] ℚ_[p])

abbrev Vertex := BruhatTits.Vertices (PadicInt.subring p)

def standard : Vertex p := Vertices.mk (Lattice.standard (PadicInt.subring p))

def residueEquiv : IsLocalRing.ResidueField (PadicInt.subring p) ≃+* ZMod p := PadicInt.residueField

instance : Finite (IsLocalRing.ResidueField (PadicInt.subring p)) := Finite.of_equiv (ZMod p) (residueEquiv p).symm.toEquiv

theorem lattice_isTree : (BTgraph (R := PadicInt.subring p)).IsTree := BTtree

theorem lattice_isRegular : (BTgraph (R := PadicInt.subring p)).IsRegularOfDegree (p+1) := by
  have h := btgraph_regular (R := PadicInt.subring p)
  rwa [Nat.card_congr (residueEquiv p).toEquiv,Nat.card_zmod] at h

theorem scalar_eq_diagonal (u : ℚ_[p]ˣ) :
    GeneralLinearGroup.scalar (Fin 2) u = GeneralLinearGroup.embDiagonal ℚ_[p] (Fin 2) u := by
  apply Units.ext
  rfl

theorem scalar_fixes (u : ℚ_[p]ˣ) (x : Vertex p) : GeneralLinearGroup.scalar (Fin 2) u • x = x := by
  induction x using Quotient.inductionOn with
  | _ L =>
    change Vertices.mk (GeneralLinearGroup.scalar (Fin 2) u • L) = Vertices.mk L
    rw [scalar_eq_diagonal,Lattice.embDiagonal_smul_eq_smul]
    exact Quotient.sound (Lattice.smul_isSimilar _ _ _)

instance : MulAction PGL(2, ℚ_[p]) (Vertex p) := ProjGenLinGroup.mulActionOfGL (scalar_fixes p)

theorem projective_action_mk (g : GL (Fin 2) ℚ_[p]) (x : Vertex p) :
    ProjGenLinGroup.mk g • x = g • x := rfl

instance : MulAction.IsPretransitive PGL(2,ℚ_[p]) (Vertex p) where
  exists_smul_eq x y := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (GL (Fin 2) ℚ_[p]) x y
    exact ⟨ProjGenLinGroup.mk g,hg⟩

/-- The image of PGL₂(ℤₚ) in PGL₂(ℚₚ). -/
def integralProjective : Subgroup PGL(2,ℚ_[p]) :=
  (ProjGenLinGroup.map (n := Fin 2) (PadicInt.subring p).subtype).range

theorem integralProjective_eq_range : integralProjective p =
    (ProjGenLinGroup.mk.comp (GeneralLinearGroup.map (n := Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).range := by
  ext g
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective h
    exact ⟨A,rfl⟩
  · rintro ⟨A,rfl⟩
    exact ⟨ProjGenLinGroup.mk A,rfl⟩

theorem projective_adj_smul_iff (g : PGL(2,ℚ_[p])) (x y : Vertex p) :
    (BTgraph (R := PadicInt.subring p)).Adj (g • x) (g • y) ↔
    (BTgraph (R := PadicInt.subring p)).Adj x y := by
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
  exact adj_smul_smul_iff_adj A x y

private theorem comap_integral :
    (integralProjective p).comap ProjGenLinGroup.mk =
      MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (standard p) := by
  have he : integralProjective p =
      ((GeneralLinearGroup.map (n := Fin 2) (PadicInt.subring p).subtype).range).map ProjGenLinGroup.mk := by
    ext g
    constructor
    · rintro ⟨h,rfl⟩
      obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective h
      exact ⟨_,⟨A,rfl⟩,rfl⟩
    · rintro ⟨_,⟨A,rfl⟩,rfl⟩
      exact ⟨ProjGenLinGroup.mk A,rfl⟩
  rw [he,Subgroup.comap_map_eq,ProjGenLinGroup.ker_mk,GeneralLinearGroup.center_eq_range_scalar,
    standard,stabilizer_mk_standard_eq_sup,sup_comm]
  have hdiag : GeneralLinearGroup.scalar (Fin 2) =
      GeneralLinearGroup.embDiagonal ℚ_[p] (Fin 2) := by ext x : 1; exact scalar_eq_diagonal p x
  rw [hdiag]

theorem stabilizer_standard : MulAction.stabilizer PGL(2,ℚ_[p]) (standard p) = integralProjective p := by
  ext g
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
  change A ∈ MulAction.stabilizer (GL (Fin 2) ℚ_[p]) (standard p) ↔
    A ∈ (integralProjective p).comap ProjGenLinGroup.mk
  rw [comap_integral]

/-- Left cosets PGL₂(ℚₚ)/PGL₂(ℤₚ) are precisely homothety classes of rank-two lattices. -/
def cosetEquivVertex : (PGL(2,ℚ_[p]) ⧸ integralProjective p) ≃ Vertex p :=
  (Subgroup.quotientEquivOfEq (stabilizer_standard p).symm).trans
    (Equiv.ofBijective (MulAction.ofQuotientStabilizer PGL(2,ℚ_[p]) (standard p))
      ⟨MulAction.injective_ofQuotientStabilizer _ _, fun x => by
        obtain ⟨g,hg⟩ := MulAction.exists_smul_eq PGL(2,ℚ_[p]) (standard p) x
        exact ⟨QuotientGroup.mk g,hg⟩⟩)

theorem cosetEquivVertex_mk (g : PGL(2,ℚ_[p])) :
    cosetEquivVertex p (QuotientGroup.mk g) = g • standard p := rfl

def cosetGraph : SimpleGraph (PGL(2,ℚ_[p]) ⧸ integralProjective p) :=
  (BTgraph (R := PadicInt.subring p)).comap (cosetEquivVertex p)

def cosetGraphIso : cosetGraph p ≃g BTgraph (R := PadicInt.subring p) :=
  SimpleGraph.Iso.comap (cosetEquivVertex p) _

theorem cosetGraph_isTree : (cosetGraph p).IsTree := (cosetGraphIso p).isTree_iff.mpr (lattice_isTree p)

instance (x : PGL(2,ℚ_[p]) ⧸ integralProjective p) : Fintype ((cosetGraph p).neighborSet x) :=
  Fintype.ofEquiv _ ((cosetGraphIso p).mapNeighborSet x).symm

theorem cosetGraph_isRegular : (cosetGraph p).IsRegularOfDegree (p+1) := by
  intro x
  rw [← SimpleGraph.card_neighborSet_eq_degree,Fintype.card_congr ((cosetGraphIso p).mapNeighborSet x),
    SimpleGraph.card_neighborSet_eq_degree]
  exact lattice_isRegular p _

end IntervalsTuran.LPS1988.PadicTree
