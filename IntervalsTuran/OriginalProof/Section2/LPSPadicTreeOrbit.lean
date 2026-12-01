/- The arithmetic orbit on the homogeneous p-adic tree. -/
module
public import IntervalsTuran.OriginalProof.Section2.LPSPadicStabilizer
public import IntervalsTuran.OriginalProof.Section2.QuaternionTreeOrbit
public import IntervalsTuran.OriginalProof.Section2.LPSPadicNeighbor

@[expose] public section
noncomputable section
open scoped MatrixGroups
open BruhatTits
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct IntervalsTuran.LPS1988
variable {p : ℕ} [Fact p.Prime]

/-- Left projective multiplication acts by graph automorphisms on lattice vertices. -/
def padicTreeAction (p : ℕ) [Fact p.Prime] :
    PGL(2,ℚ_[p]) →* ((BTgraph (R := PadicInt.subring p)) ≃g (BTgraph (R := PadicInt.subring p))) where
  toFun g := {toEquiv := MulAction.toPerm g
              map_rel_iff' := PadicTree.projective_adj_smul_iff p g _ _}
  map_one' := by
    ext x
    exact one_smul PGL(2,ℚ_[p]) (x : PadicTree.Vertex p)
  map_mul' g h := by
    ext x
    exact mul_smul g h (x : PadicTree.Vertex p)

/-- The orbit of the standard lattice is an isomorphism of the two actual trees. -/
def lambdaPadicTreeIso (h4 : p%4=1) :
    lambdaGraph (Fact.out : p.Prime) h4 ≃g BTgraph (R := PadicInt.subring p) :=
  lambdaOrbitIso (Fact.out : p.Prime) h4 _ ((padicTreeAction p).comp (lambdaPadic p h4))
    (PadicTree.standard p) (PadicTree.lattice_isTree p).connected (PadicTree.lattice_isRegular p)
    (lambdaPadic_orbit_injective h4) (padic_generator_adj h4)

@[simp] theorem lambdaPadicTreeIso_apply (h4 : p%4=1) (g : Lambda p) :
    lambdaPadicTreeIso h4 g = lambdaPadic p h4 g • PadicTree.standard p := rfl

/-- The p+1 integral prime-norm directions give all neighbors without repetition. -/
def padicDirectionsEquiv (h4 : p%4=1) :
    LPSGeneratorIndex p ≃ (BTgraph (R := PadicInt.subring p)).neighborSet (PadicTree.standard p) := by
  have he : lambdaPadicTreeIso h4 (1 : Lambda p) = PadicTree.standard p := by simp
  exact ((neighborEquiv (Fact.out : p.Prime) h4 1).trans
    ((lambdaPadicTreeIso h4).mapNeighborSet 1)).trans (Equiv.cast (congrArg (fun x =>
      ↥((BTgraph (R := PadicInt.subring p)).neighborSet x)) he))

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
