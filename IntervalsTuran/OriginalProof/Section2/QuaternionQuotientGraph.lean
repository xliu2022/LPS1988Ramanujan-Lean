/- Cayley graphs of normal quotients of the integral quaternion tree. -/
module
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaTree
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} (hp : p.Prime) (h4 : p%4=1) (N : Subgroup (Lambda p)) [N.Normal]

/-- The Cayley graph on Λ(2)/N with the images of the original p+1 integral
directions. Passing to a SimpleGraph erases loops and consolidates repeats. -/
def quotientGraph : SimpleGraph (Lambda p ⧸ N) where
  Adj x y := x ≠ y ∧ ∃ t : LPSGeneratorIndex p,
    QuotientGroup.mk (direction hp h4 t) = x⁻¹*y
  symm := ⟨by
    rintro x y ⟨h,t,ht⟩
    refine ⟨h.symm,lpsGeneratorConjEquiv hp.pos t,?_⟩
    simp only [direction_conj,QuotientGroup.mk_inv,ht,mul_inv_rev,inv_inv]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in the group quotient is equivalent to adjacency between some
lifts in the original tree, for every pair of distinct cosets. -/
theorem quotientGraph_adj_iff_lifts (x y : Lambda p ⧸ N) :
    (quotientGraph hp h4 N).Adj x y ↔ x ≠ y ∧
      ∃ u v : Lambda p, QuotientGroup.mk u = x ∧ QuotientGroup.mk v = y ∧ (lambdaGraph hp h4).Adj u v := by
  constructor
  · rintro ⟨hne,t,ht⟩
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨hne,u,u*direction hp h4 t,rfl,?_,t,by simp⟩
    rw [QuotientGroup.mk_mul,ht,mul_inv_cancel_left]
  · rintro ⟨hne,u,v,rfl,rfl,t,ht⟩
    refine ⟨hne,t,?_⟩
    rw [ht,QuotientGroup.mk_mul,QuotientGroup.mk_inv]

/-- A multiplicative equivalence that matches all generator labels induces
the corresponding graph isomorphism. -/
def quotientGraphIso {G : Type*} [Group G] (Y : SimpleGraph G)
    (lab : LPSGeneratorIndex p → G) (e : (Lambda p ⧸ N) ≃* G)
    (hl : ∀ t, e (QuotientGroup.mk (direction hp h4 t)) = lab t)
    (ha : ∀ x y, Y.Adj x y ↔ x ≠ y ∧ ∃ t, lab t = x⁻¹*y) :
    quotientGraph hp h4 N ≃g Y where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    rw [ha]
    constructor
    · rintro ⟨hne,t,ht⟩
      refine ⟨fun h => hne (congrArg e h),t,e.injective ?_⟩
      rw [hl,map_mul,map_inv]
      exact ht
    · rintro ⟨hne,t,ht⟩
      refine ⟨fun h => hne (e.injective h),t,?_⟩
      rw [← hl,ht,map_mul,map_inv]
      rfl

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
