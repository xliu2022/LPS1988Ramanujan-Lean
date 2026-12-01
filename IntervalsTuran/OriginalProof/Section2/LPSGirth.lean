/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSCayleyGraph
public import IntervalsTuran.OriginalProof.Section2.LPSGirthArithmetic
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Girth of the actual fixed-degree-prime LPS simple graph

Every cycle in the actual PSL₂ graph produces a nonempty reduced quaternion
word. Its norm is at least `4*q^2`. No spectral estimate or generation
statement is used. Finiteness and degree `138` supply a cycle, so the
natural-valued girth is not the acyclic junk value `0`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace IntervalsTuran.Spectral.FiniteCayley

/-- A finite Cayley simple graph of degree at least two has a cycle.
Connectedness is unnecessary. -/
theorem simpleGraph_not_isAcyclic (G : FiniteCayley) (hdegree : 2 ≤ G.valency) :
    ¬ G.simpleGraph.IsAcyclic := by
  classical
  intro hacyclic
  obtain ⟨u, v, w, hw, hmax⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G.simpleGraph
  have hsubset : G.simpleGraph.neighborFinset u ⊆ {w.snd} := by
    intro x hx
    have hadj := (G.simpleGraph.mem_neighborFinset u x).mp hx
    have hmem : x ∈ w.support := by
      by_contra hnmem
      have hlong := hmax x v (.cons hadj.symm w) (hw.cons hnmem)
      simp only [SimpleGraph.Walk.length_cons] at hlong
      omega
    exact Finset.mem_singleton.mpr (hacyclic.eq_snd_of_adj_start hw hadj hmem)
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree,
    simpleGraph_degree] at hcard
  omega

end IntervalsTuran.Spectral.FiniteCayley

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- The exact integer lower bound for every actual graph cycle. -/
theorem simpleGraph_cycle_length_bound (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {u : PSL2 q} (w : (simpleGraph q hq D).Walk u u)
    (hw : w.IsCycle) : 4 * q^2 ≤ 137^w.length := by
  have hwordne : walkGeneratorWord q hq D w ≠ [] := by
    intro hnil
    have hlen := walkGeneratorWord_length q hq D w
    rw [hnil, List.length_nil] at hlen
    have hpos := hw.three_le_length
    omega
  simpa only [walkGeneratorWord_length] using
    closed_reduced_word_length_bound q hq D (walkGeneratorWord q hq D w)
      (wordIsReduced_walkGeneratorWord q hq D w hw.isTrail) hwordne
      (wordPSL_closedWalk q hq D w)

/-- The original LPS lower bound, stated for every actual cycle. -/
theorem simpleGraph_cycle_log_length_bound (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {u : PSL2 q} (w : (simpleGraph q hq D).Walk u u)
    (hw : w.IsCycle) : 2 * Real.log (q : ℝ) / Real.log 137 ≤ (w.length : ℝ) :=
  log_length_bound_of_four_mul_sq_le_pow (by omega)
    (simpleGraph_cycle_length_bound q hq D w hw)

theorem simpleGraph_not_isAcyclic (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) : ¬ (simpleGraph q hq D).IsAcyclic := by
  apply (cayley q hq D).simpleGraph_not_isAcyclic
  rw [cayley_valency]
  norm_num

/-- The natural-valued girth is realized by an actual cycle. -/
theorem simpleGraph_exists_girth_cycle (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) :
    ∃ (u : PSL2 q) (w : (simpleGraph q hq D).Walk u u),
      w.IsCycle ∧ (simpleGraph q hq D).girth = w.length :=
  SimpleGraph.exists_girth_eq_length.mpr (simpleGraph_not_isAcyclic q hq D)

/-- Stronger integer form of the fixed-137 nonbipartite LPS girth estimate. -/
theorem simpleGraph_girth_pow_bound (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) : 4 * q^2 ≤ 137^(simpleGraph q hq D).girth := by
  obtain ⟨u, w, hw, hg⟩ := simpleGraph_exists_girth_cycle q hq D
  rw [hg]
  exact simpleGraph_cycle_length_bound q hq D w hw

/-- LPS Theorem 3.4 in the fixed degree-prime `137` PSL₂ case.
This theorem has no arithmetic growth, spectral, or generation hypothesis. -/
theorem simpleGraph_girth_lower_bound (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) :
    2 * Real.log (q : ℝ) / Real.log 137 ≤ ((simpleGraph q hq D).girth : ℝ) :=
  log_length_bound_of_four_mul_sq_le_pow (by omega) (simpleGraph_girth_pow_bound q hq D)

/-- An exact integer cutoff formulation, avoiding real logarithms. -/
theorem simpleGraph_egirth_lower_bound (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) (hn : 137^n < 4 * q^2) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (simpleGraph q hq D).egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro u w hw
  have hbound := simpleGraph_cycle_length_bound q hq D w hw
  have hlength : n < w.length := by
    by_contra hnot
    have hle : w.length ≤ n := by omega
    have hpow : 137^w.length ≤ 137^n := pow_le_pow_right' (by norm_num) hle
    omega
  exact_mod_cast Nat.succ_le_of_lt hlength

/-- A closed graph theorem with square-root existence already discharged
by `q ≡ 1 mod 548`. -/
theorem canonicalSimpleGraph_girth_pow_bound (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) : 4 * q^2 ≤ 137^(canonicalSimpleGraph q hq hmod).girth :=
  simpleGraph_girth_pow_bound q hq _

theorem canonicalSimpleGraph_girth_lower_bound (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) :
    2 * Real.log (q : ℝ) / Real.log 137 ≤
      ((canonicalSimpleGraph q hq hmod).girth : ℝ) :=
  simpleGraph_girth_lower_bound q hq _

end IntervalsTuran.OriginalProof.Section2.LPS
