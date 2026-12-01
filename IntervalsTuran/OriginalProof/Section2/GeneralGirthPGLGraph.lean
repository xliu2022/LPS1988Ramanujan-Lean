/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLWords
public import IntervalsTuran.OriginalProof.Section2.LPSGirth
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # The actual nonsquare-branch LPS graph and its cycles -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.GeneralPGL
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

noncomputable instance pglFintype (q : ℕ) [Fact q.Prime] : Fintype PGL(2, ZMod q) := by
  classical
  letI : Fintype (GL (Fin 2) (ZMod q)) := Fintype.ofInjective Units.val Units.val_injective
  exact Fintype.ofSurjective _ Matrix.ProjGenLinGroup.mk_surjective

def generators (a : Parameters p) : Finset PGL(2, ZMod a.q) := by
  classical
  exact Finset.univ.image (label a)

theorem one_not_mem (a : Parameters p) : 1 ∉ generators a := by
  classical
  simp [generators, label_ne_one]

theorem inv_mem (a : Parameters p) {x : PGL(2, ZMod a.q)} (h : x ∈ generators a) :
    x⁻¹ ∈ generators a := by
  classical
  simp only [generators, Finset.mem_image, Finset.mem_univ, true_and] at h ⊢
  obtain ⟨t, rfl⟩ := h
  exact ⟨_, label_conj a t⟩

/-- The simple graph forgets multiplicities if quaternion labels coincide. -/
def cayley (a : Parameters p) : IntervalsTuran.Spectral.FiniteCayley where
  Vertex := PGL(2, ZMod a.q)
  fintype := pglFintype a.q
  decidableEq := Classical.decEq _
  generators := generators a
  one_not_mem := one_not_mem a
  inverse_closed := fun _ => inv_mem a

def simpleGraph (a : Parameters p) : SimpleGraph PGL(2, ZMod a.q) :=
  (cayley a).simpleGraph

instance (a : Parameters p) : DecidableRel (simpleGraph a).Adj :=
  inferInstanceAs (DecidableRel (cayley a).simpleGraph.Adj)

@[simp] theorem simpleGraph_adj (a : Parameters p) (u v : PGL(2, ZMod a.q)) :
    (simpleGraph a).Adj u v ↔ u⁻¹ * v ∈ generators a := Iff.rfl

theorem cayley_valency (a : Parameters p) (hsize : 2*p < a.q^2) :
    (cayley a).valency = p+1 := by
  classical
  change (Finset.univ.image (label a)).card = _
  rw [Finset.card_image_of_injective _ (label_injective a hsize), Finset.card_univ,
    Fintype.card_coe]
  exact card_lpsQuaternionShell_eq_prime_add_one a.degreePrime a.degreeModFour

theorem simpleGraph_isRegular (a : Parameters p) (hsize : 2*p < a.q^2) :
    (simpleGraph a).IsRegularOfDegree (p+1) :=
  fun u => ((cayley a).simpleGraph_degree u).trans (cayley_valency a hsize)

@[simp] theorem wordProduct_nil (a : Parameters p) :
    wordProduct a [] = 1 := rfl

@[simp] theorem wordProduct_cons (a : Parameters p)
    (t : LPSGeneratorIndex p) (word : List (LPSGeneratorIndex p)) :
    wordProduct a (t :: word) = label a t * wordProduct a word := by
  simp only [wordProduct, List.map_cons, List.prod_cons]

theorem simpleGraph_adj_iff_exists_generator (a : Parameters p) (u v : PGL(2, ZMod a.q)) :
    (simpleGraph a).Adj u v ↔
      ∃ t : LPSGeneratorIndex p, label a t = u⁻¹ * v := by
  classical
  rw [simpleGraph_adj, generators]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- An integer-generator label of a directed graph edge. -/
def edgeGenerator (a : Parameters p)
    {u v : PGL(2, ZMod a.q)} (h : (simpleGraph a).Adj u v) : LPSGeneratorIndex p :=
  Classical.choose ((simpleGraph_adj_iff_exists_generator a u v).mp h)

theorem edgeGenerator_spec (a : Parameters p)
    {u v : PGL(2, ZMod a.q)} (h : (simpleGraph a).Adj u v) :
    label a (edgeGenerator a h) = u⁻¹ * v :=
  Classical.choose_spec ((simpleGraph_adj_iff_exists_generator a u v).mp h)

/-- Read a graph walk in order as a word in the original integer quaternions. -/
def walkGeneratorWord (a : Parameters p)
    {u v : PGL(2, ZMod a.q)} : (simpleGraph a).Walk u v → List (LPSGeneratorIndex p)
  | .nil => []
  | .cons h w => edgeGenerator a h :: walkGeneratorWord a w

@[simp] theorem walkGeneratorWord_nil (a : Parameters p) (u : PGL(2, ZMod a.q)) :
    walkGeneratorWord a (.nil : (simpleGraph a).Walk u u) = [] := rfl

@[simp] theorem walkGeneratorWord_cons (a : Parameters p) {u v z : PGL(2, ZMod a.q)} (h : (simpleGraph a).Adj u v)
    (w : (simpleGraph a).Walk v z) :
    walkGeneratorWord a (.cons h w) =
      edgeGenerator a h :: walkGeneratorWord a w := rfl

@[simp] theorem walkGeneratorWord_length (a : Parameters p) {u v : PGL(2, ZMod a.q)} (w : (simpleGraph a).Walk u v) :
    (walkGeneratorWord a w).length = w.length := by
  induction w with
  | nil => rfl
  | cons h w ih => simp only [walkGeneratorWord_cons, List.length_cons,
      SimpleGraph.Walk.length_cons, ih]

/-- Multiplying the edge labels telescopes to the displacement of the walk. -/
theorem wordPGL_walkGeneratorWord (a : Parameters p) {u v : PGL(2, ZMod a.q)} (w : (simpleGraph a).Walk u v) :
    wordProduct a (walkGeneratorWord a w) = u⁻¹ * v := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [walkGeneratorWord_cons, wordProduct_cons, edgeGenerator_spec, ih]
    simp only [mul_assoc, mul_inv_cancel_left]

theorem wordPGL_closedWalk (a : Parameters p) {u : PGL(2, ZMod a.q)} (w : (simpleGraph a).Walk u u) :
    wordProduct a (walkGeneratorWord a w) = 1 := by
  simpa only [inv_mul_cancel] using wordPGL_walkGeneratorWord a w

theorem edgeGenerator_ne_conjugate_of_ne (a : Parameters p) {u v z : PGL(2, ZMod a.q)} (h : (simpleGraph a).Adj u v)
    (h' : (simpleGraph a).Adj v z) (hzu : z ≠ u) :
    edgeGenerator a h' ≠ lpsGeneratorConjEquiv a.degreePrime.pos (edgeGenerator a h) := by
  intro he
  have hm := congrArg (label a) he
  rw [edgeGenerator_spec, label_conj, edgeGenerator_spec] at hm
  have hz := congrArg (fun g : PGL(2, ZMod a.q) => v * g) hm
  exact hzu (by simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using hz)

/-- No trail can contain two consecutive inverse generator labels. -/
theorem wordIsReduced_walkGeneratorWord (a : Parameters p) {u v : PGL(2, ZMod a.q)} (w : (simpleGraph a).Walk u v)
    (hw : w.IsTrail) : LPSWordIsReduced a.degreePrime.pos (walkGeneratorWord a w) := by
  induction w with
  | nil => exact List.IsChain.nil
  | @cons u v z h w ih =>
    have htail := hw.of_cons
    cases w with
    | nil => exact List.IsChain.singleton _
    | @cons v x z h' w =>
      apply List.IsChain.cons_cons
      · apply edgeGenerator_ne_conjugate_of_ne a h h'
        intro hxu
        subst x
        have hnot := (SimpleGraph.Walk.isTrail_cons h (.cons h' w)).mp hw |>.2
        apply hnot
        exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
      · exact ih htail

/-- A graph trail supplies the existing length-indexed reduced-word object. -/
def trailReducedWord (a : Parameters p)
    {u v : PGL(2, ZMod a.q)} (w : (simpleGraph a).Walk u v) (hw : w.IsTrail) :
    LPSReducedWord a.degreePrime.pos w.length :=
  ⟨⟨walkGeneratorWord a w, walkGeneratorWord_length a w⟩,
    wordIsReduced_walkGeneratorWord a w hw⟩



/-- Every cycle of the actual simple PGL Cayley graph satisfies the LPS integer bound.
There is no size hypothesis, including when distinct input labels coincide. -/
theorem cycle_length_bound (a : Parameters p) {u : PGL(2, ZMod a.q)}
    (w : (simpleGraph a).Walk u u) (hw : w.IsCycle) :
    a.q^4 ≤ 4 * p^w.length :=
  reducedWord_length_bound a (by have h := hw.three_le_length; omega)
    (trailReducedWord a w hw.isTrail) (wordPGL_closedWalk a w)

theorem closed_walk_even (a : Parameters p) {u : PGL(2, ZMod a.q)}
    (w : (simpleGraph a).Walk u u) : Even w.length := by
  simpa only [walkGeneratorWord_length] using
    word_length_even a (walkGeneratorWord a w) (wordPGL_closedWalk a w)

theorem simpleGraph_egirth_lower_bound (a : Parameters p) (n : ℕ) (hn : 4*p^n < a.q^4) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (simpleGraph a).egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro u w hw
  have hb := cycle_length_bound a w hw
  have hlt : n < w.length := by
    by_contra! h
    have ht := pow_le_pow_right' a.degreePrime.one_lt.le h
    omega
  exact_mod_cast Nat.succ_le_of_lt hlt

/-- The ordinary natural-valued girth is attained whenever the graph contains a cycle. -/
theorem girth_pow_of_not_acyclic (a : Parameters p) (h : ¬ (simpleGraph a).IsAcyclic) :
    a.q^4 ≤ 4 * p^(simpleGraph a).girth := by
  obtain ⟨u, w, hw, he⟩ := SimpleGraph.exists_girth_eq_length.mpr h
  rw [he]
  exact cycle_length_bound a w hw

theorem girth_lower_bound_of_not_acyclic (a : Parameters p) (h : ¬ (simpleGraph a).IsAcyclic) :
    (4 * Real.log (a.q : ℝ) - Real.log 4) / Real.log (p : ℝ) ≤
      ((simpleGraph a).girth : ℝ) :=
  log_bound_of_four_mul_pow a.degreePrime.one_lt a.prime.pos (girth_pow_of_not_acyclic a h)

end IntervalsTuran.OriginalProof.Section2.GeneralPGL
