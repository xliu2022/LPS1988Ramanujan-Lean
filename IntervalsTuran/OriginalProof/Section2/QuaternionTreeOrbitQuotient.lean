/- The left orbits of a congruence subgroup on the arithmetic tree. -/
module
public import IntervalsTuran.OriginalProof.Section2.QuaternionTreeOrbit
public import IntervalsTuran.OriginalProof.Section2.QuaternionQuotientGraph
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
variable {p : ℕ} (hp : p.Prime) (h4 : p%4=1) {W P : Type*} [Group P] [MulAction P W]
variable (H : SimpleGraph W) (φ : Lambda p →* P) (N : Subgroup (Lambda p)) [N.Normal]
variable (e : lambdaGraph hp h4 ≃g H) (he : ∀ g x, e (g*x) = φ g • e x)
include he

/-- Two arithmetic vertices have the same orbit under the image of N precisely when
their preimages in the simply transitive group have the same congruence class. -/
theorem lambdaOrbitQuotient_eq_iff (x y : Lambda p) :
    (Quotient.mk'' (e x) : MulAction.orbitRel.Quotient (N.map φ) W) = Quotient.mk'' (e y) ↔
    (QuotientGroup.mk x : Lambda p ⧸ N) = QuotientGroup.mk y := by
  change Quotient.mk (MulAction.orbitRel (N.map φ) W) _ = Quotient.mk _ _ ↔ _
  rw [Quotient.eq]
  change (∃ n : N.map φ, n • e y = e x) ↔ _
  constructor
  · rintro ⟨⟨g,⟨n,hn,rfl⟩⟩,h⟩
    change φ n • e y = e x at h
    rw [←he] at h
    rw [←e.injective h,QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff n).mpr hn,one_mul]
  · intro h
    let n := x*y⁻¹
    have hn : n ∈ N := (QuotientGroup.eq_one_iff n).mp (by
      change (QuotientGroup.mk (x*y⁻¹) : Lambda p ⧸ N) = 1
      rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,h,mul_inv_cancel])
    refine ⟨⟨φ n,⟨n,hn,rfl⟩⟩,?_⟩
    change φ n • e y = e x
    rw [←he]
    simp [n]

/-- Projecting an arithmetic group element and then taking its arithmetic vertex
identifies the congruence quotient with the left orbits of the image subgroup. -/
def lambdaOrbitQuotientEquiv : (Lambda p ⧸ N) ≃ MulAction.orbitRel.Quotient (N.map φ) W := by
  let f : (Lambda p ⧸ N) → MulAction.orbitRel.Quotient (N.map φ) W :=
    Quotient.lift (fun x => Quotient.mk'' (e x)) fun x y h =>
      (lambdaOrbitQuotient_eq_iff hp h4 H φ N e he x y).mpr (Quotient.sound h)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
    exact (lambdaOrbitQuotient_eq_iff hp h4 H φ N e he x y).mp
  · intro a
    induction a using Quotient.inductionOn' with
    | h v =>
      obtain ⟨x,rfl⟩ := e.surjective v
      exact ⟨QuotientGroup.mk x,rfl⟩

@[simp] theorem lambdaOrbitQuotientEquiv_mk (x : Lambda p) :
    lambdaOrbitQuotientEquiv hp h4 H φ N e he (QuotientGroup.mk x) = Quotient.mk'' (e x) := rfl

/-- The quotient graph is the actual graph on left orbits, with adjacency descended
from the arithmetic tree. The target subgroup is the image inside the ambient group. -/
def lambdaOrbitQuotientIso : quotientGraph hp h4 N ≃g H.map
    (Quotient.mk'' : W → MulAction.orbitRel.Quotient (N.map φ) W) := by
  let E := lambdaOrbitQuotientEquiv hp h4 H φ N e he
  refine { toEquiv := E, map_rel_iff' := ?_ }
  intro a b
  change (H.map _).Adj (E a) (E b) ↔ (quotientGraph hp h4 N).Adj a b
  rw [SimpleGraph.map_adj',quotientGraph_adj_iff_lifts]
  constructor
  · rintro ⟨hne,u,v,huv,hu,hv⟩
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    exact ⟨fun h => hne (congrArg E h),x,y,E.injective hu,E.injective hv,e.map_adj_iff.mp huv⟩
  · rintro ⟨hne,u,v,rfl,rfl,huv⟩
    exact ⟨fun h => hne (E.injective h),e u,e v,e.map_adj_iff.mpr huv,rfl,rfl⟩

@[simp] theorem lambdaOrbitQuotientIso_mk (x : Lambda p) :
    lambdaOrbitQuotientIso hp h4 H φ N e he (QuotientGroup.mk x) = Quotient.mk'' (e x) := rfl

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
#print axioms IntervalsTuran.OriginalProof.Section2.QuaternionCongruence.lambdaOrbitQuotientIso
