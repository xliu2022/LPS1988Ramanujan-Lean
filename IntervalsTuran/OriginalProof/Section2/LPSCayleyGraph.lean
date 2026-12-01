/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSReducedWords
public import IntervalsTuran.OriginalProof.Section2.LPSFamily
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# The actual LPS Cayley graph and its labelled walks

The finite Cayley data used by the spectral development define a simple graph
without a generation or spectral hypothesis. Its graph adjacency operator is
the existing Cayley operator. Every graph walk has an integer-generator word
of the same length, and a trail gives a reduced word. These facts connect the
existing quaternion arithmetic to the standard graph library.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Matrix

namespace IntervalsTuran.Spectral.FiniteCayley

noncomputable section

/-- The simple graph of inverse-closed, nonidentity Cayley generators.
Right multiplication agrees with the existing adjacency operator. -/
def simpleGraph (G : FiniteCayley) : SimpleGraph G.Vertex where
  Adj u v := u⁻¹ * v ∈ G.generators
  symm.symm u v h := by
    have hi := G.inverse_closed _ h
    simpa only [mul_inv_rev, inv_inv] using hi
  loopless.irrefl u := by
    simpa only [inv_mul_cancel] using G.one_not_mem

@[simp] theorem simpleGraph_adj (G : FiniteCayley) (u v : G.Vertex) :
    G.simpleGraph.Adj u v ↔ u⁻¹ * v ∈ G.generators := Iff.rfl

instance simpleGraphDecidableRel (G : FiniteCayley) :
    DecidableRel G.simpleGraph.Adj := by
  change DecidableRel (fun u v : G.Vertex => u⁻¹ * v ∈ G.generators)
  infer_instance

theorem simpleGraph_neighborFinset (G : FiniteCayley) (u : G.Vertex) :
    G.simpleGraph.neighborFinset u = G.generators.image (fun s => u * s) := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, simpleGraph_adj, Finset.mem_image]
  constructor
  · intro h
    exact ⟨u⁻¹ * v, h, by simp⟩
  · rintro ⟨s, hs, rfl⟩
    simpa only [inv_mul_cancel_left] using hs

theorem simpleGraph_degree (G : FiniteCayley) (u : G.Vertex) :
    G.simpleGraph.degree u = G.valency := by
  change (G.simpleGraph.neighborFinset u).card = G.generators.card
  rw [simpleGraph_neighborFinset]
  exact Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)

theorem simpleGraph_isRegular (G : FiniteCayley) :
    G.simpleGraph.IsRegularOfDegree G.valency := G.simpleGraph_degree

/-- The standard graph adjacency matrix acts by the original finite Cayley sum. -/
theorem simpleGraph_adjMatrix_mulVec (G : FiniteCayley) (f : G.Vertex → ℝ)
    (u : G.Vertex) :
    (G.simpleGraph.adjMatrix ℝ *ᵥ f) u = G.adjacency f u := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, simpleGraph_neighborFinset]
  rw [Finset.sum_image]
  · rfl
  · intro a ha b hb h
    exact mul_left_cancel h

end

end IntervalsTuran.Spectral.FiniteCayley

namespace IntervalsTuran.OriginalProof.Section2.LPS

noncomputable section

/-- The actual fixed-degree-prime LPS graph on `PSL₂(ZMod q)`. -/
def simpleGraph (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    SimpleGraph (PSL2 q) := (cayley q hq D).simpleGraph

instance simpleGraphDecidableRel (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) : DecidableRel (simpleGraph q hq D).Adj :=
  inferInstanceAs (DecidableRel (cayley q hq D).simpleGraph.Adj)

@[simp] theorem simpleGraph_adj (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (u v : PSL2 q) :
    (simpleGraph q hq D).Adj u v ↔ u⁻¹ * v ∈ generators q hq D := Iff.rfl

theorem simpleGraph_degree (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (u : PSL2 q) : (simpleGraph q hq D).degree u = 138 :=
  ((cayley q hq D).simpleGraph_degree u).trans (cayley_valency q hq D)

theorem simpleGraph_isRegular (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) : (simpleGraph q hq D).IsRegularOfDegree 138 :=
  simpleGraph_degree q hq D

theorem simpleGraph_card_vertices (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) : Fintype.card (PSL2 q) = q * (q^2 - 1) / 2 :=
  cayley_order q hq D

theorem simpleGraph_eq_of_rootData (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D E : RootData q) : simpleGraph q hq D = simpleGraph q hq E := by
  ext u v
  simp only [simpleGraph_adj, generators_eq_of_rootData q hq D E]

/-- A graph defined without separately supplied square-root data, using the
already proved sufficient congruence on the residue prime. -/
def canonicalSimpleGraph (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) : SimpleGraph (PSL2 q) :=
  simpleGraph q hq (chosenRoots q hq hmod)

instance canonicalSimpleGraphDecidableRel (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) : DecidableRel (canonicalSimpleGraph q hq hmod).Adj :=
  inferInstanceAs (DecidableRel (simpleGraph q hq (chosenRoots q hq hmod)).Adj)

theorem canonicalSimpleGraph_isRegular (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) : (canonicalSimpleGraph q hq hmod).IsRegularOfDegree 138 :=
  simpleGraph_isRegular q hq _

theorem simpleGraph_adj_iff_exists_generator (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (u v : PSL2 q) :
    (simpleGraph q hq D).Adj u v ↔
      ∃ a : IntegerGenerator, generatorPSL q hq D a = u⁻¹ * v := by
  classical
  simp only [simpleGraph_adj, generators, Finset.mem_image, Finset.mem_univ, true_and]

/-- The unique integer-generator label of a directed graph edge. -/
def edgeGenerator (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    {u v : PSL2 q} (h : (simpleGraph q hq D).Adj u v) : IntegerGenerator :=
  Classical.choose ((simpleGraph_adj_iff_exists_generator q hq D u v).mp h)

theorem edgeGenerator_spec (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    {u v : PSL2 q} (h : (simpleGraph q hq D).Adj u v) :
    generatorPSL q hq D (edgeGenerator q hq D h) = u⁻¹ * v :=
  Classical.choose_spec ((simpleGraph_adj_iff_exists_generator q hq D u v).mp h)

theorem edgeGenerator_unique (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    {u v : PSL2 q} (h : (simpleGraph q hq D).Adj u v) (a : IntegerGenerator)
    (ha : generatorPSL q hq D a = u⁻¹ * v) : edgeGenerator q hq D h = a :=
  generatorPSL_injective q hq D ((edgeGenerator_spec q hq D h).trans ha.symm)

/-- Read a graph walk in order as a word in the original integer quaternions. -/
def walkGeneratorWord (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    {u v : PSL2 q} : (simpleGraph q hq D).Walk u v → List IntegerGenerator
  | .nil => []
  | .cons h w => edgeGenerator q hq D h :: walkGeneratorWord q hq D w

@[simp] theorem walkGeneratorWord_nil (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (u : PSL2 q) :
    walkGeneratorWord q hq D (.nil : (simpleGraph q hq D).Walk u u) = [] := rfl

@[simp] theorem walkGeneratorWord_cons (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {u v z : PSL2 q} (h : (simpleGraph q hq D).Adj u v)
    (w : (simpleGraph q hq D).Walk v z) :
    walkGeneratorWord q hq D (.cons h w) =
      edgeGenerator q hq D h :: walkGeneratorWord q hq D w := rfl

@[simp] theorem walkGeneratorWord_length (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {u v : PSL2 q} (w : (simpleGraph q hq D).Walk u v) :
    (walkGeneratorWord q hq D w).length = w.length := by
  induction w with
  | nil => rfl
  | cons h w ih => simp only [walkGeneratorWord_cons, List.length_cons,
      SimpleGraph.Walk.length_cons, ih]

/-- Multiplying the edge labels telescopes to the displacement of the walk. -/
theorem wordPSL_walkGeneratorWord (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {u v : PSL2 q} (w : (simpleGraph q hq D).Walk u v) :
    wordPSL q hq D (walkGeneratorWord q hq D w) = u⁻¹ * v := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [walkGeneratorWord_cons, wordPSL_cons, edgeGenerator_spec, ih]
    simp only [mul_assoc, mul_inv_cancel_left]

theorem wordPSL_closedWalk (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {u : PSL2 q} (w : (simpleGraph q hq D).Walk u u) :
    wordPSL q hq D (walkGeneratorWord q hq D w) = 1 := by
  simpa only [inv_mul_cancel] using wordPSL_walkGeneratorWord q hq D w

theorem edgeGenerator_ne_conjugate_of_ne (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {u v z : PSL2 q} (h : (simpleGraph q hq D).Adj u v)
    (h' : (simpleGraph q hq D).Adj v z) (hzu : z ≠ u) :
    edgeGenerator q hq D h' ≠ conjugateGenerator (edgeGenerator q hq D h) := by
  intro he
  have hm := congrArg (generatorPSL q hq D) he
  rw [edgeGenerator_spec, generatorPSL_conjugate, edgeGenerator_spec] at hm
  have hz := congrArg (fun a : PSL2 q => v * a) hm
  exact hzu (by simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using hz)

/-- No trail can contain two consecutive inverse generator labels. -/
theorem wordIsReduced_walkGeneratorWord (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {u v : PSL2 q} (w : (simpleGraph q hq D).Walk u v)
    (hw : w.IsTrail) : WordIsReduced (walkGeneratorWord q hq D w) := by
  induction w with
  | nil => exact List.IsChain.nil
  | @cons u v z h w ih =>
    have htail := hw.of_cons
    cases w with
    | nil => exact List.IsChain.singleton _
    | @cons v x z h' w =>
      apply List.IsChain.cons_cons
      · apply edgeGenerator_ne_conjugate_of_ne q hq D h h'
        intro hxu
        subst x
        have hnot := (SimpleGraph.Walk.isTrail_cons h (.cons h' w)).mp hw |>.2
        apply hnot
        exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
      · exact ih htail

/-- A graph trail supplies the existing length-indexed reduced-word object. -/
def trailReducedWord (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    {u v : PSL2 q} (w : (simpleGraph q hq D).Walk u v) (hw : w.IsTrail) :
    ReducedWord w.length :=
  ⟨⟨walkGeneratorWord q hq D w, walkGeneratorWord_length q hq D w⟩,
    wordIsReduced_walkGeneratorWord q hq D w hw⟩

end

end IntervalsTuran.OriginalProof.Section2.LPS
