/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsCounterexampleWitnesses

/-! # The exact diameter of the `p=65537, q=5` graph
The sixty checked generators give minimum degree at least half the order.
Each nonadjacent pair then has a common neighbor. -/
@[expose] public section
open scoped MatrixGroups
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2.GeneralPGL

private theorem walk_length_le_two_of_half_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ x, Fintype.card V ≤ 2*G.degree x)
    (u v : V) : ∃ w : G.Walk u v, w.length ≤ 2 := by
  classical
  by_cases heq : u = v
  · subst v; exact ⟨.nil, by simp⟩
  by_cases hadj : G.Adj u v
  · exact ⟨hadj.toWalk, by simp⟩
  let S := G.neighborFinset u
  let T := G.neighborFinset v
  have hu : u ∉ S ∪ T := by
    simp [S,T, G.mem_neighborFinset, G.adj_comm, hadj]
  have hcard : (S ∪ T).card < Fintype.card V := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
    exact ⟨u, Finset.mem_univ _, hu⟩
  have hi : (S ∩ T).Nonempty := by
    rw [← Finset.card_pos]
    have h := Finset.card_union_add_card_inter S T
    have hs : S.card = G.degree u := rfl
    have ht : T.card = G.degree v := rfl
    have hu := hdeg u; have hv := hdeg v
    omega
  obtain ⟨z, hz⟩ := hi
  obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hz
  exact ⟨.cons ((G.mem_neighborFinset _ _).mp hu) (((G.mem_neighborFinset _ _).mp hv).symm.toWalk), by simp⟩

/-- This graph is connected and has actual ordinary diameter exactly two. -/
theorem smallModulus_connected_diameter_two :
    (simpleGraph smallModulus65537).Connected ∧ (simpleGraph smallModulus65537).diam = 2 := by
  let G := simpleGraph smallModulus65537
  have hcard : Fintype.card PGL(2, ZMod smallModulus65537.q) = 120 := by
    rw [← Nat.card_eq_fintype_card, card_pgl_two_zmod]; rfl
  have hdeg (x) : Fintype.card PGL(2, ZMod smallModulus65537.q) ≤ 2 * G.degree x := by
    rw [hcard, show G.degree x = (cayley smallModulus65537).valency from
      (cayley smallModulus65537).simpleGraph_degree x]
    have hsixty := smallModulus_valency_ge_sixty
    omega
  have hw := walk_length_le_two_of_half_degree G hdeg
  have hconn : G.Connected := ⟨fun x y => ⟨(hw x y).choose⟩⟩
  refine ⟨hconn, le_antisymm ?_ ?_⟩
  · obtain ⟨u,v,huv⟩ := G.exists_dist_eq_diam
    obtain ⟨w,hw⟩ := hw u v
    exact huv ▸ (G.dist_le w).trans hw
  · have hne := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
    simpa only [SimpleGraph.diam, ENat.toNat_ofNat] using ENat.toNat_le_toNat smallModulus_ediam_ge_two hne

/-- Counterexample to the simultaneous, unrestricted two-prime formulation
of the numerical diameter upper bound at the end of Section 5. -/
theorem smallModulus_printed_diameter_false :
    ¬ (((simpleGraph smallModulus65537).diam : ℝ) ≤
      2 * Real.log 120 / Real.log 65537 + 2 * Real.log 2 / Real.log 65537 + 1) :=
  fun h => smallModulus_connected_incompatible_with_printed_diameter ⟨smallModulus_connected_diameter_two.1,h⟩
end IntervalsTuran.LPS1988
