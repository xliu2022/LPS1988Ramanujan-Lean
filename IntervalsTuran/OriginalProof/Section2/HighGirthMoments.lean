/- Local trace identity for the spectral-distribution theorem of LPS (Prop. 4.3). -/
module
public import IntervalsTuran.OriginalProof.Section2.AlonBoppana
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section
noncomputable section
open Finset Matrix
namespace IntervalsTuran.LPS1988

/-- Length-n walk counts to the root from height j in the (b+1)-regular tree. -/
def treeEntry (b : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n+1, 0 => (b+1 : ℕ) * treeEntry b n 1
  | n+1, j+1 => treeEntry b n j + b*treeEntry b n (j+2)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem short_path_extend {x z v y : V} (hx : G.Adj x z) (w : G.Walk z y)
    (hp : (w.cons hx).IsPath) (hv : G.Adj v x) (hvz : v ≠ z)
    (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → w.length+2 < c.length) :
    ((w.cons hx).cons hv).IsPath := by
  apply hp.cons
  intro hm
  obtain heq | hm := List.mem_cons.mp hm
  · exact hv.ne heq
  let s := w.takeUntil v hm
  have hpos : 0 < s.length := by
    by_contra! h
    exact hvz ((SimpleGraph.Walk.eq_of_length_eq_zero (p := s) (by omega)).symm)
  have hxnot := ((SimpleGraph.Walk.cons_isPath_iff hx w).mp hp).2
  have hpath : (s.cons hx).IsPath :=
    (hp.of_cons.takeUntil hm).cons (fun h => hxnot (w.support_takeUntil_subset_support hm h))
  let c := (s.cons hx).cons hv
  have hc : c.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, ?_⟩
    · simpa [c] using hpath
    · simp [c]; omega
  have hbound := hg v c hc
  have hs : s.length ≤ w.length := w.length_takeUntil_le_length hm
  simp only [c, SimpleGraph.Walk.length_cons] at hbound
  omega

/-- A path of height j gives the exact tree matrix entry when there is no
cycle of length at most n+j. This form does not need graph connectivity. -/
theorem adjacency_pow_eq_treeEntry {b : ℕ} (hreg : G.IsRegularOfDegree (b+1))
    (n : ℕ) {x y : V} (w : G.Walk x y) (hp : w.IsPath)
    (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → n+w.length < c.length) :
    (G.adjMatrix ℝ ^ n) x y = treeEntry b n w.length := by
  induction n generalizing x y with
  | zero =>
    have hiff : w.length=0 ↔ x=y := w.length_eq_zero_iff.trans hp.nil_iff_eq
    simp [treeEntry, Matrix.one_apply, hiff]
  | succ n ih =>
    rw [pow_succ', G.adjMatrix_mul_apply]
    cases w with
    | nil =>
      rename_i x
      have hh (z : V) (hz : z ∈ G.neighborFinset x) :
          (G.adjMatrix ℝ ^ n) z x = treeEntry b n 1 := by
        let s : G.Walk z x := SimpleGraph.Walk.cons ((G.mem_neighborFinset x z).mp hz).symm .nil
        apply ih s
        · apply SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          simpa using ((G.mem_neighborFinset x z).mp hz).ne.symm
        · intro a c hc; simpa [s] using hg a c hc
      rw [Finset.sum_congr rfl hh]
      simp [treeEntry, hreg x, nsmul_eq_mul]
    | @cons x z y hx w =>
      have hz : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hx
      rw [← Finset.add_sum_erase _ _ hz]
      have hh := ih w hp.of_cons (by intro a c hc; have := hg a c hc; simp at this; omega)
      have hchildren (v : V) (hv : v ∈ (G.neighborFinset x).erase z) :
          (G.adjMatrix ℝ ^ n) v y = treeEntry b n (w.length+2) := by
        have hvx := ((G.mem_neighborFinset x v).mp (Finset.mem_of_mem_erase hv)).symm
        let s := (w.cons hx).cons hvx
        have hs : s.IsPath := short_path_extend G hx w hp hvx (Finset.ne_of_mem_erase hv)
          (by intro a c hc; have := hg a c hc; simp at this; omega)
        exact ih s hs (by
          intro a c hc; have he := hg a c hc
          simp only [s, SimpleGraph.Walk.length_cons] at he ⊢; omega)
      have hc : ((G.neighborFinset x).erase z).card = b := by
        rw [Finset.card_erase_of_mem hz, SimpleGraph.card_neighborFinset_eq_degree, hreg x]; omega
      rw [hh, Finset.sum_congr rfl hchildren]
      simp [hc, treeEntry, nsmul_eq_mul]

/-- Once the girth exceeds n, the empirical n'th spectral moment equals
the regular tree's n'th moment, even before taking a limit. -/
theorem spectral_moment_eq_tree {b : ℕ} (hreg : G.IsRegularOfDegree (b+1))
    (n : ℕ) (hg : ∀ (a : V) (c : G.Walk a a), c.IsCycle → n < c.length) :
    ∑ i, (adjacencyEigenvalues G i)^n = Fintype.card V * treeEntry b n 0 := by
  rw [← trace_adjacency_pow, Matrix.trace]
  have hh (x : V) : (G.adjMatrix ℝ ^ n) x x = treeEntry b n 0 := by
    apply adjacency_pow_eq_treeEntry G hreg n (SimpleGraph.Walk.nil : G.Walk x x) .nil
    simpa using hg
  simp [Matrix.diag, hh, nsmul_eq_mul]

end IntervalsTuran.LPS1988
