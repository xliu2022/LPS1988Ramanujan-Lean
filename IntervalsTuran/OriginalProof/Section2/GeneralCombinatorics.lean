/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Independent sets and colorings of a regular graph with a Ramanujan bound

Proposition 5.2 of Lubotzky, Phillips and Sarnak, *Ramanujan graphs* (1988),
and the chromatic conclusion of case (ii)(d).  The operator hypothesis controls
the whole zero-sum space, as appropriate to the nonbipartite branch. The test
function is the authors' two-valued function scaled to avoid any division.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace IntervalsTuran.LPS1988

variable {V : Type*} [Fintype V]

/-- The real adjacency operator has norm at most `θ` on the zero-sum space. -/
def HasZeroSumAdjacencyBound (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∑ v, f v) = 0 →
    Real.sqrt (∑ v, ((G.adjMatrix ℝ *ᵥ f) v) ^ 2) ≤ θ * Real.sqrt (∑ v, (f v) ^ 2)

theorem sum_two_values [DecidableEq V] (s : Finset V) (a b : ℝ) :
    (∑ v : V, if v ∈ s then a else b) =
      (s.card : ℝ) * a + ((Fintype.card V : ℝ) - s.card) * b := by
  have hc : ((sᶜ.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - s.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ s)]
  rw [← Finset.sum_add_sum_compl s]
  have hs : (∑ v ∈ s, if v ∈ s then a else b) = ∑ _v ∈ s, a :=
    Finset.sum_congr rfl (fun v hv => by simp [hv])
  have ht : (∑ v ∈ sᶜ, if v ∈ s then a else b) = ∑ _v ∈ sᶜ, b :=
    Finset.sum_congr rfl (fun v hv => by simp [Finset.mem_compl.mp hv])
  rw [hs, ht]
  simp only [Finset.sum_const, nsmul_eq_mul, hc]

/-- Two-valued zero-sum test for an operator whose steps leave a fixed set.
The estimate is unchanged by repetitions among the steps. -/
theorem card_mul_degree_le_of_operator [DecidableEq V] (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    (op : (V → ℝ) → V → ℝ)
    (hbound : ∀ f : V → ℝ, (∑ v, f v)=0 →
      Real.sqrt (∑ v, (op f v)^2) ≤ θ * Real.sqrt (∑ v, (f v)^2))
    (s : Finset V) (hact : ∀ v ∈ s, op (fun x => if x ∈ s then
      (Fintype.card V : ℝ) - s.card else -(s.card : ℝ)) v = (k : ℝ) * -(s.card : ℝ)) :
    (s.card : ℝ) * k ≤ θ * Fintype.card V := by
  let n : ℝ := Fintype.card V
  let r : ℝ := s.card
  let f : V → ℝ := fun v => if v ∈ s then n - r else -r
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hf : (∑ v, f v) = 0 := by
    change (∑ v : V, if v ∈ s then n-r else -r) = 0
    rw [sum_two_values]; change r * (n-r) + (n-r) * -r = 0; ring
  have hvar : (∑ v, (f v)^2) = n * r * (n-r) := by
    calc
      _ = ∑ v : V, if v ∈ s then (n-r)^2 else (-r)^2 := by
        apply Finset.sum_congr rfl
        intro v _; by_cases h : v ∈ s <;> simp [f, h]
      _ = _ := by rw [sum_two_values]; change r*(n-r)^2+(n-r)*(-r)^2 = _; ring
  have hsmall : r * ((k : ℝ) * -r)^2 ≤ ∑ v, (op f v)^2 := by
    calc
      _ = ∑ _v ∈ s, ((k : ℝ) * -r)^2 := by simp [r]
      _ = ∑ v ∈ s, (op f v)^2 :=
        Finset.sum_congr rfl (fun v hv => by rw [hact v hv])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  have hnorm := hbound f hf
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), hvar] at hsq
  change r * k ≤ θ * n
  obtain hr0 | hrpos := eq_or_lt_of_le hr
  · rw [← hr0, zero_mul]; exact mul_nonneg hθ hn
  have hprod : r * (r * k)^2 ≤ r * (θ^2 * n * (n-r)) := by
    nlinarith only [hsmall.trans hsq]
  have hsq1 := (mul_le_mul_iff_right₀ hrpos).mp hprod
  have hsq2 : (r * k)^2 ≤ (θ * n)^2 := by
    nlinarith only [hsq1, mul_nonneg (mul_nonneg (sq_nonneg θ) hn) hr]
  exact (sq_le_sq₀ (mul_nonneg hr (Nat.cast_nonneg _)) (mul_nonneg hθ hn)).mp hsq2

/-- The quantitative conclusion of the zero-sum test for each independent set.
It applies to every finite simple regular graph with the indicated norm bound. -/
theorem independent_card_mul_degree_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) {θ : ℝ} (hθ : 0 ≤ θ)
    (hbound : HasZeroSumAdjacencyBound G θ) (s : Finset V) (hs : G.IsIndepSet s) :
    (s.card : ℝ) * k ≤ θ * Fintype.card V := by
  classical
  apply card_mul_degree_le_of_operator k hθ (fun f => G.adjMatrix ℝ *ᵥ f) hbound s
  intro v hv
  let n : ℝ := Fintype.card V
  let r : ℝ := s.card
  let f : V → ℝ := fun x => if x ∈ s then n-r else -r
  change (G.adjMatrix ℝ *ᵥ f) v = (k : ℝ) * -r
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  calc
    _ = ∑ _w ∈ G.neighborFinset v, -r := by
      apply Finset.sum_congr rfl
      intro w hw
      have hvw := (G.mem_neighborFinset v w).mp hw
      have hnmem : w ∉ s := fun hw' => hs hv hw' hvw.ne hvw
      simp [f, hnmem]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, hreg v]

/-- The finite color classes partition the vertices into independent sets. -/
theorem order_le_chromaticNumber_mul_indepNum (G : SimpleGraph V) :
    Fintype.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
  classical
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  calc
    Fintype.card V = ∑ c : Fin G.chromaticNumber.toNat,
        (Finset.univ.filter (fun v : V => C v = c)).card := by
      exact Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := fun v => C v) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _c : Fin G.chromaticNumber.toNat, G.indepNum := by
      apply Finset.sum_le_sum
      intro c _
      apply SimpleGraph.IsIndepSet.card_le_indepNum
      simpa only [SimpleGraph.Coloring.colorClass, Finset.coe_filter, Finset.coe_univ, Finset.mem_univ, true_and] using
        C.isIndepSet_colorClass c
    _ = _ := by simp

/-- LPS Proposition 5.2 and its chromatic corollary, with the paper's constants. -/
theorem independent_and_chromatic_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] {k : ℕ} (hk : 0 < k) (hreg : G.IsRegularOfDegree k)
    {θ : ℝ} (hθ : 0 < θ) (hbound : HasZeroSumAdjacencyBound G θ) :
    (G.indepNum : ℝ) ≤ θ / k * Fintype.card V ∧
      (k : ℝ) / θ ≤ G.chromaticNumber.toNat := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have h := independent_card_mul_degree_le G hreg hθ.le hbound S hS.isIndepSet
  rw [hS.card_eq] at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hk']; exact h
  · apply (div_le_iff₀ hθ).mpr
    have hc : (Fintype.card V : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * G.indepNum := by
      exact_mod_cast order_le_chromaticNumber_mul_indepNum G
    apply (mul_le_mul_iff_left₀ hn).mp
    calc
      (k : ℝ) * Fintype.card V = (Fintype.card V : ℝ) * k := mul_comm ..
      _ ≤ ((G.chromaticNumber.toNat : ℝ) * G.indepNum) * k :=
        mul_le_mul_of_nonneg_right hc hk'.le
      _ = (G.chromaticNumber.toNat : ℝ) * (G.indepNum * k : ℝ) := by ring
      _ ≤ (G.chromaticNumber.toNat : ℝ) * (θ * Fintype.card V) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring

/-- The usual Ramanujan norm bound on the nonconstant space gives exactly
Proposition 5.2, on every nonempty regular graph of degree at least two. -/
theorem alon_proposition_5_2 (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {k : ℕ} (hk : 1 < k) (hreg : G.IsRegularOfDegree k)
    (hbound : HasZeroSumAdjacencyBound G (2 * Real.sqrt ((k : ℝ) - 1))) :
    (G.indepNum : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) - 1) / k * Fintype.card V ∧
      (k : ℝ) / (2 * Real.sqrt ((k : ℝ) - 1)) ≤ G.chromaticNumber.toNat := by
  have hkr : (1 : ℝ) < k := by exact_mod_cast hk
  exact independent_and_chromatic_bounds G (Nat.zero_lt_of_lt hk) hreg
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hkr))) hbound

end IntervalsTuran.LPS1988
