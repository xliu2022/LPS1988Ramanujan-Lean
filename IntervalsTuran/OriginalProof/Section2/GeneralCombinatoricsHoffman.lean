/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatorics
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsProjective

/-! # Hoffman's independence bound and its application to the LPS graphs -/
@[expose] public section
noncomputable section
open scoped BigOperators Matrix Classical MatrixGroups

namespace IntervalsTuran.LPS1988
variable {V : Type*} [Fintype V] [Nonempty V]

/-- A two-sided centered spectral estimate implies Hoffman's ratio bound.
The denominator improves the one in the printed Proposition 5.2. -/
theorem hoffman_indepNum_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0<k) (hreg : G.IsRegularOfDegree k) {θ : ℝ} (hθ : 0≤θ)
    (hbound : HasZeroSumAdjacencyBound G θ) :
    (G.indepNum:ℝ) ≤ θ / ((k:ℝ)+θ) * Fintype.card V := by
  classical
  obtain ⟨s,hsn⟩ := G.exists_isNIndepSet_indepNum
  have hs := hsn.isIndepSet
  let n : ℝ := Fintype.card V
  let r : ℝ := s.card
  let f (x : V) : ℝ := if x∈s then n-r else -r
  let Af := G.adjMatrix ℝ *ᵥ f
  have hn : 0<n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hr : 0≤r := Nat.cast_nonneg _
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hsum : ∑ x, f x = 0 := by
    change (∑ x:V, if x∈s then n-r else -r)=0
    rw [sum_two_values]; change r*(n-r)+(n-r)*(-r)=0; ring
  have hvar : (∑ x, (f x)^2) = n*r*(n-r) := by
    calc _ = ∑ x:V, if x∈s then (n-r)^2 else (-r)^2 := by
           apply Finset.sum_congr rfl; intro x _; by_cases hx : x∈s <;> simp [f,hx]
         _ = _ := by rw [sum_two_values]; change r*(n-r)^2+(n-r)*(-r)^2 = _; ring
  have hAf (x : V) (hx : x∈s) : Af x = k*(-r) := by
    change (G.adjMatrix ℝ *ᵥ f) x = _
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    calc
      _ = ∑ _y ∈ G.neighborFinset x, -r := by
        apply Finset.sum_congr rfl
        intro y hy
        have hadj := (G.mem_neighborFinset x y).mp hy
        have hnmem : y∉s := fun h => hs hx h hadj.ne hadj
        simp [f,hnmem]
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree,hreg x]
  have hsumAf : ∑ x, Af x = 0 := by
    change (∑ x, (G.adjMatrix ℝ *ᵥ f) x) = 0
    rw [←one_dotProduct, Matrix.dotProduct_mulVec]
    change ∑ x, ((1 : V → ℝ) ᵥ* G.adjMatrix ℝ) x * f x = 0
    have hone (x) : ((1 : V → ℝ) ᵥ* G.adjMatrix ℝ) x = (k:ℝ) := by
      simp [SimpleGraph.adjMatrix_vecMul_apply,hreg x]
    simp only [hone,←Finset.mul_sum,hsum,mul_zero]
  have henergy : (∑ x, f x * Af x) = -(n*r^2*k) := by
    have hpoint (x) : f x * Af x = (if x∈s then n*Af x else 0) - r*Af x := by
      by_cases h : x∈s <;> simp [f,h] <;> ring
    simp only [hpoint,Finset.sum_sub_distrib,←Finset.mul_sum,hsumAf,mul_zero,sub_zero]
    rw [←Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc
      _ = ∑ _x∈s, n*(k*(-r)) := by apply Finset.sum_congr rfl; intro x hx; rw [hAf x hx]
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; change r*(n*(k*(-r)))=_; ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => -f x) Af
  simp only [neg_mul,Finset.sum_neg_distrib,henergy,neg_neg,neg_sq] at hcs
  have hnorm := hbound f hsum
  have hh : n*r^2*k ≤ θ*(n*r*(n-r)) := calc
    _ ≤ Real.sqrt (∑ x, (f x)^2) * Real.sqrt (∑ x, (Af x)^2) := hcs
    _ ≤ Real.sqrt (∑ x, (f x)^2) * (θ * Real.sqrt (∑ x, (f x)^2)) :=
      mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ = _ := by
      rw [←hvar]
      rw [show ∀ a : ℝ, a*(θ*a) = θ*a^2 by intro a; ring,
          Real.sq_sqrt (Finset.sum_nonneg (fun x _ => sq_nonneg _))]
  rw [←hsn.card_eq]
  change r ≤ θ / ((k:ℝ)+θ) * n
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : (0:ℝ)<k+θ)]
  rcases eq_or_lt_of_le hr with hz | hp
  · rw [←hz,zero_mul]; exact mul_nonneg hθ hn.le
  have hprod : (n*r)*(r*((k:ℝ)+θ)) ≤ (n*r)*(θ*n) := by nlinarith only [hh]
  exact (mul_le_mul_iff_right₀ (mul_pos hn hp)).mp hprod

end IntervalsTuran.LPS1988
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

/-- Hoffman's stronger bound on each simple regular LPS residue graph. -/
theorem hoffman_of_representation (a : Parameters p) (hsize : 2*p<a.q^2)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    ((simpleGraph a).indepNum:ℝ) ≤ (2*Real.sqrt p) / ((p:ℝ)+1+2*Real.sqrt p) *
      Fintype.card PSL(2,ZMod a.q) := by
  have hs := simple_zeroSumBound_of_representation a hsize hb
  simpa only [Nat.cast_succ] using LPS1988.hoffman_indepNum_bound (simpleGraph a) (Nat.succ_pos p)
    (simpleGraph_isRegular a hsize) (by positivity : (0:ℝ)≤2*Real.sqrt p)
    ((cayley a).simpleGraph_zeroSumAdjacencyBound hs)
end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
