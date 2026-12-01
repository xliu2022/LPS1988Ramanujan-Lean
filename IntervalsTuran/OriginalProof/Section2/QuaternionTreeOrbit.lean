/- Orbit identification for the LPS quaternion tree and a connected action target. -/
module
public import IntervalsTuran.OriginalProof.Section2.QuaternionLambdaTree
public import IntervalsTuran.OriginalProof.Section2.TreeLocalIsomorphism
public import Mathlib.Algebra.Order.Group.End

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} (hp : p.Prime) (h4 : p%4=1)
variable {W : Type*} (H : SimpleGraph W) (ρ : Lambda p →* (H ≃g H)) (o : W)

/-- The image of an edge out of any group element is a translate of the edge out of 1. -/
def lambdaOrbitHom (hd : ∀ t, H.Adj o (ρ (direction hp h4 t) o)) : lambdaGraph hp h4 →g H where
  toFun x := ρ x o
  map_rel' := by
    rintro x y ⟨t,ht⟩
    have he : x*direction hp h4 t = y := by rw [ht,mul_inv_cancel_left]
    rw [←he,map_mul,RelIso.mul_apply]
    exact (ρ x).map_adj_iff.mpr (hd t)

/-- In a group action a trivial point stabilizer makes its orbit map injective. -/
theorem injective_orbit_of_trivial_stabilizer
    (hs : ∀ γ : Lambda p, ρ γ o = o → γ=1) : Function.Injective (fun x => ρ x o) := by
  intro x y h
  change ρ x o = ρ y o at h
  have he : ρ (y⁻¹*x) o = o := by
    rw [map_mul,RelIso.mul_apply,h,map_inv,RelIso.inv_apply_self]
  exact (inv_mul_eq_one.mp (hs (y⁻¹*x) he)).symm

/-- Local regularity plus a free base point makes the orbit exhaust the connected graph. -/
def lambdaOrbitIso [H.LocallyFinite] (hc : H.Connected) (hr : H.IsRegularOfDegree (p+1))
    (hf : Function.Injective (fun γ : Lambda p => ρ γ o))
    (hd : ∀ t, H.Adj o (ρ (direction hp h4 t) o)) : lambdaGraph hp h4 ≃g H := by
  let f := lambdaOrbitHom hp h4 H ρ o hd
  have hl (x) : Function.Bijective (f.mapNeighborSet x) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro u v he
      exact Subtype.ext (hf (congrArg Subtype.val he))
    · rw [SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.card_neighborSet_eq_degree,
        lambdaGraph_regular hp h4 x,hr]
  have hs := LPS1988.surjective_of_local_surjective f (fun x => (hl x).2) hc
  refine {toEquiv := Equiv.ofBijective f ⟨hf,hs⟩, map_rel_iff' := ?_}
  intro x y
  change H.Adj (f x) (f y) ↔ (lambdaGraph hp h4).Adj x y
  refine ⟨fun h => ?_,f.map_adj⟩
  obtain ⟨v,hv⟩ := (hl x).2 ⟨f y,h⟩
  have he : v.val = y := hf (congrArg Subtype.val hv)
  exact he ▸ v.property

@[simp] theorem lambdaOrbitIso_apply [H.LocallyFinite] (hc : H.Connected)
    (hr : H.IsRegularOfDegree (p+1)) (hf : Function.Injective (fun γ : Lambda p => ρ γ o))
    (hd : ∀ t, H.Adj o (ρ (direction hp h4 t) o)) (x : Lambda p) :
    lambdaOrbitIso hp h4 H ρ o hc hr hf hd x = ρ x o := rfl

end IntervalsTuran.OriginalProof.Section2.QuaternionCongruence
#print axioms IntervalsTuran.OriginalProof.Section2.QuaternionCongruence.lambdaOrbitIso
