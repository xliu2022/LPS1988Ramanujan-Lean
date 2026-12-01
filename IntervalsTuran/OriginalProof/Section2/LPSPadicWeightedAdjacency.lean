/- Descent of the unweighted adjacency of the p-adic tree to the labelled LPS operator. -/
module
public import IntervalsTuran.OriginalProof.Section2.LPSPadicTreeOrbit
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaperGroups

@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators Classical
open BruhatTits
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct IntervalsTuran.LPS1988 QuaternionCongruence
variable {p : ℕ} [Fact p.Prime]

/-- Summing a pulled-back function over actual lattice neighbors counts each integral
direction once, even when several neighboring vertices have the same reduction. -/
theorem padicTree_sum_neighbors (h4 : p%4=1) {G R : Type*} [Group G] [AddCommMonoid R]
    (k : Lambda p →* G) (f : G → R) (v : PadicTree.Vertex p) :
    (∑ w : (BTgraph (R := PadicInt.subring p)).neighborSet v,
      f (k ((lambdaPadicTreeIso h4).symm w.val))) =
    ∑ t : LPSGeneratorIndex p, f (k ((lambdaPadicTreeIso h4).symm v) *
      k (direction (Fact.out : p.Prime) h4 t)) := by
  let e := lambdaPadicTreeIso h4
  obtain ⟨g,rfl⟩ := e.surjective v
  let B := (neighborEquiv (Fact.out : p.Prime) h4 g).trans (e.mapNeighborSet g)
  change (∑ w : (BTgraph (R := PadicInt.subring p)).neighborSet (e g), f (k (e.symm w.val))) =
    ∑ t : LPSGeneratorIndex p, f (k (e.symm (e g)) * k (direction (Fact.out : p.Prime) h4 t))
  rw [← Equiv.sum_comp B]
  apply Finset.sum_congr rfl
  intro t _
  change f (k (e.symm (e (g * direction _ _ t)))) = _
  rw [e.symm_apply_apply,e.symm_apply_apply,map_mul]

namespace GeneralPGL
/-- Projection of the p-adic lattice tree by actual quaternion congruence reduction. -/
def padicProjection (a : Parameters p) (v : PadicTree.Vertex p) : PGL(2,ZMod a.q) :=
  lambdaQuotientEquiv a (QuotientGroup.mk ((lambdaPadicTreeIso a.degreeModFour).symm v))

/-- The graph adjacency upstairs intertwines the finite weighted operator with pullback,
including parameters where different labels coincide or contribute loops. -/
theorem padic_weighted_adjacency (a : Parameters p) (f : EuclideanSpace ℝ PGL(2,ZMod a.q))
    (v : PadicTree.Vertex p) :
    (∑ w : (BTgraph (R := PadicInt.subring p)).neighborSet v, f (padicProjection a w.val)) =
      weightedAdjacency a f (padicProjection a v) := by
  let k := (lambdaQuotientEquiv a).toMonoidHom.comp (QuotientGroup.mk' _)
  have hk (t : LPSGeneratorIndex p) :
      k (direction (Fact.out : p.Prime) a.degreeModFour t) = label a t :=
    lambdaQuotientEquiv_generator a (representation_estimate a) t
  rw [LabelledHecke.adjacency_apply]
  exact (padicTree_sum_neighbors a.degreeModFour k f v).trans (Finset.sum_congr rfl
    (fun t _ => by rw [hk]; rfl))
end GeneralPGL

namespace GeneralPSLAll
/-- Projection of the p-adic lattice tree by actual quaternion congruence reduction. -/
def padicProjection (a : Parameters p) (v : PadicTree.Vertex p) : PSL(2,ZMod a.q) :=
  lambdaQuotientEquiv a (QuotientGroup.mk ((lambdaPadicTreeIso a.degreeModFour).symm v))

/-- The graph adjacency upstairs intertwines the finite weighted operator with pullback,
including parameters where different labels coincide or contribute loops. -/
theorem padic_weighted_adjacency (a : Parameters p) (f : EuclideanSpace ℝ PSL(2,ZMod a.q))
    (v : PadicTree.Vertex p) :
    (∑ w : (BTgraph (R := PadicInt.subring p)).neighborSet v, f (padicProjection a w.val)) =
      weightedAdjacency a f (padicProjection a v) := by
  let k := (lambdaQuotientEquiv a).toMonoidHom.comp (QuotientGroup.mk' _)
  have hk (t : LPSGeneratorIndex p) :
      k (direction (Fact.out : p.Prime) a.degreeModFour t) = label a t :=
    lambdaQuotientEquiv_generator a (representation_estimate a) t
  rw [LabelledHecke.adjacency_apply]
  exact (padicTree_sum_neighbors a.degreeModFour k f v).trans (Finset.sum_congr rfl
    (fun t _ => by rw [hk]; rfl))
end GeneralPSLAll
end IntervalsTuran.OriginalProof.Section2
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.padic_weighted_adjacency
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.padic_weighted_adjacency
