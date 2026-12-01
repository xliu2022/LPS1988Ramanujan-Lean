/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Locally bijective homomorphisms to trees
A locally injective homomorphism preserves the absence of backtracking. Acyclicity
of the target then turns each image of a path into a path. Local surjectivity
lifts successive steps of any target walk. -/
@[expose] public section
namespace IntervalsTuran.LPS1988
open SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem mapped_path_edges_chain (f : G →g H)
    (hl : ∀ x, Function.Injective (f.mapNeighborSet x))
    {x y : V} (w : G.Walk x y) (hw : w.IsPath) :
    ((w.map f).edges).IsChain (· ≠ ·) := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    have hp := (Walk.cons_isPath_iff h w).mp hw
    have ht := ih hp.1
    cases w with
    | nil => simp
    | @cons y t z h' w =>
      have hx : x ≠ t := by
        rintro rfl
        exact hp.2 (by simp)
      have hfx : f x ≠ f t := by
        intro e
        have hh : f.mapNeighborSet y ⟨x,h.symm⟩ = f.mapNeighborSet y ⟨t,h'⟩ := Subtype.ext e
        exact hx (congrArg Subtype.val (hl y hh))
      apply List.IsChain.cons_cons _ ht
      intro he
      rcases Sym2.eq_iff.mp he with ⟨hh,_⟩ | ⟨hh,_⟩
      · exact (f.map_adj h).ne hh
      · exact hfx hh

/-- Local injections into an acyclic target preserve simple paths. -/
theorem path_map_of_local_injective (f : G →g H)
    (hl : ∀ x, Function.Injective (f.mapNeighborSet x))
    (ht : H.IsAcyclic) {x y : V} (w : G.Walk x y) (hw : w.IsPath) :
    (w.map f).IsPath :=
  (ht.isPath_iff_isChain _).mpr (mapped_path_edges_chain f hl w hw)

/-- A connected graph mapping locally injectively into a forest embeds on vertices. -/
theorem injective_of_local_injective_to_forest (f : G →g H)
    (hl : ∀ x, Function.Injective (f.mapNeighborSet x))
    (hc : G.Connected) (ht : H.IsAcyclic) : Function.Injective f := by
  intro x y he
  obtain ⟨w,hw⟩ := hc.exists_isPath x y
  cases w with
  | nil => rfl
  | @cons x z y hx w =>
    exfalso
    have hp := path_map_of_local_injective f hl ht (Walk.cons hx w) hw
    have hn := ((Walk.cons_isPath_iff (f.map_adj hx) (w.map f)).mp hp).2
    exact hn ((congrArg (fun v : W => v ∈ (w.map f).support) he).mpr (w.map f).end_mem_support)

/-- From a nonempty source, local surjectivity reaches every vertex of a connected target. -/
theorem surjective_of_local_surjective (f : G →g H)
    (hl : ∀ x, Function.Surjective (f.mapNeighborSet x))
    [Nonempty V] (hc : H.Connected) : Function.Surjective f := by
  classical
  have lift {u v : W} (w : H.Walk u v) (hu : ∃ x, f x=u) : ∃ y, f y=v := by
    induction w with
    | nil => exact hu
    | @cons u t v h w ih =>
      obtain ⟨x,rfl⟩ := hu
      obtain ⟨y,hy⟩ := hl x ⟨t,h⟩
      exact ih ⟨y.val,congrArg Subtype.val hy⟩
  let x := Classical.choice (inferInstance : Nonempty V)
  intro y
  obtain ⟨w⟩ := hc.preconnected (f x) y
  exact lift w ⟨x,rfl⟩

/-- A locally bijective graph homomorphism from a connected graph to a tree
induces a graph isomorphism whose vertex map is the original homomorphism. -/
noncomputable def graphIsoOfLocallyBijectiveToTree (f : G →g H)
    (hl : ∀ x, Function.Bijective (f.mapNeighborSet x))
    (hc : G.Connected) (ht : H.IsTree) : G ≃g H := by
  have hi := injective_of_local_injective_to_forest f (fun x => (hl x).1) hc ht.isAcyclic
  let _ : Nonempty V := hc.nonempty
  have hs := surjective_of_local_surjective f (fun x => (hl x).2) ht.connected
  refine { toEquiv := Equiv.ofBijective f ⟨hi,hs⟩, map_rel_iff' := ?_ }
  intro x y
  change H.Adj (f x) (f y) ↔ G.Adj x y
  refine ⟨fun h => ?_,f.map_adj⟩
  obtain ⟨u,hu⟩ := (hl x).2 ⟨f y,h⟩
  have hxy : u.val = y := hi (congrArg Subtype.val hu)
  exact hxy ▸ u.property

@[simp] theorem graphIsoOfLocallyBijectiveToTree_apply (f : G →g H)
    (hl : ∀ x, Function.Bijective (f.mapNeighborSet x)) (hc : G.Connected) (ht : H.IsTree) (x : V) :
    graphIsoOfLocallyBijectiveToTree f hl hc ht x = f x := rfl

end IntervalsTuran.LPS1988
#print axioms IntervalsTuran.LPS1988.graphIsoOfLocallyBijectiveToTree
