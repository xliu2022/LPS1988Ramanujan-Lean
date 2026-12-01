/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSCayleyGraph
public import IntervalsTuran.OriginalProof.Section2.SpectralEigenvalues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Polynomial tests for the LPS diameter estimate (Section 5)
The nonbipartite case only requires the adjacency spectrum off the constants.
An adjacency polynomial of degree less than a distance has zero kernel there.
Chebyshev polynomials amplify the constant eigenspace while remaining bounded
on the rest of the spectrum.
-/
@[expose] public section
open scoped BigOperators Matrix
open Polynomial
namespace IntervalsTuran.LPS1988

/-- A polynomial contracts a vector when it is bounded on every eigenvalue
whose eigenspace has a nonzero component in that vector. -/
theorem norm_aeval_le_of_spectral_support {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : Module.End ℝ E)
    (hs : A.IsSymmetric) (P : ℝ[X])
    (x : E) (hb : ∀ i, |P.eval (hs.eigenvalues rfl i)| ≤ 1 ∨
      (hs.eigenvectorBasis rfl).repr x i = 0) :
    ‖aeval A P x‖ ≤ ‖x‖ := by
  let b := hs.eigenvectorBasis rfl
  have hpow (m : ℕ) (i : Fin (Module.finrank ℝ E)) :
      b.repr ((A ^ m) x) i = hs.eigenvalues rfl i ^ m * b.repr x i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' A, Module.End.mul_apply, hs.eigenvectorBasis_apply_self_apply rfl,
        ih, pow_succ']; exact (mul_assoc _ _ _).symm
  have hdiag (i : Fin (Module.finrank ℝ E)) :
      b.repr (aeval A P x) i = P.eval (hs.eigenvalues rfl i) * b.repr x i := by
    refine P.induction_on' (fun f g hf hg => ?_) (fun m c => ?_)
    · simp only [map_add, LinearMap.add_apply, PiLp.add_apply, eval_add, hf, hg, add_mul]
    · rw [← C_mul_X_pow_eq_monomial, map_mul, Module.End.mul_apply,
        aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
        map_smul, PiLp.smul_apply, smul_eq_mul, map_pow, aeval_X, hpow,
        eval_mul, eval_C, eval_pow, eval_X]
      ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ∑ i, (b.repr (aeval A P x) i)^2 := by
      rw [← b.repr.norm_map (aeval A P x), EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ i, (b.repr x i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [hdiag, mul_pow]
      rcases hb i with hi | hi
      · have hsq : (P.eval (hs.eigenvalues rfl i))^2 ≤ 1 := by
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hi 2
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (b.repr x i))
      · change b.repr x i = 0 at hi
        simp [hi]
    _ = _ := by rw [← EuclideanSpace.real_norm_sq_eq, b.repr.norm_map]

open IntervalsTuran.Spectral

private theorem zeroSum_polynomial_contraction (G : FiniteCayley) {θ : ℝ}
    (hb : G.HasZeroSumBound θ) (P : ℝ[X]) (hP : ∀ μ : ℝ, |μ| ≤ θ → |P.eval μ| ≤ 1)
    (v : G.zeroSumSpace) : ‖aeval G.adjacencyOnZeroSum P v‖ ≤ ‖v‖ := by
  let A := G.adjacencyOnZeroSum
  let hs := G.adjacencyOnZeroSum_isSymmetric
  apply norm_aeval_le_of_spectral_support A hs P v
  intro i
  left
  let b := hs.eigenvectorBasis rfl
  let w : G.zeroSumSpace := b i
  let f : G.Vertex → ℝ := fun u => (w : EuclideanSpace ℝ G.Vertex) u
  apply hP
  apply G.hasZeroSumEigenvalueBound_of_bound hb _ f w.property
  · intro he
    apply (hs.hasEigenvector_eigenvectorBasis rfl i).2
    apply Subtype.ext
    ext u
    exact congrFun he u
  · funext u
    exact congrArg (fun z : G.zeroSumSpace => (z : EuclideanSpace ℝ G.Vertex) u)
      (hs.apply_eigenvectorBasis rfl i)

theorem aeval_on_zeroSum (G : FiniteCayley) (P : ℝ[X]) (v : G.zeroSumSpace) :
    (aeval G.adjacencyOnZeroSum P v : EuclideanSpace ℝ G.Vertex) =
      aeval G.adjacencyLinear P (v : EuclideanSpace ℝ G.Vertex) := by
  have hpow (m : ℕ) : ((G.adjacencyOnZeroSum ^ m) v : EuclideanSpace ℝ G.Vertex) =
      (G.adjacencyLinear ^ m) (v : EuclideanSpace ℝ G.Vertex) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact congrArg G.adjacencyLinear ih
  refine P.induction_on' (fun f g hf hg => ?_) (fun m c => ?_)
  · simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hf, hg]
  · simp only [← C_mul_X_pow_eq_monomial, map_mul, Module.End.mul_apply, aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      map_pow, aeval_X, Submodule.coe_smul, hpow]

theorem aeval_delta_eq_zero_of_lt_dist (G : FiniteCayley) (P : ℝ[X])
    (u v : G.Vertex) (hd : P.natDegree < G.simpleGraph.dist u v) :
    (aeval G.adjacencyLinear P (WithLp.toLp 2 (Pi.single v 1))) u = 0 := by
  let A := G.simpleGraph.adjMatrix ℝ
  have hpows (m : ℕ) (f : EuclideanSpace ℝ G.Vertex) :
      ((G.adjacencyLinear ^ m) f).ofLp = A ^ m *ᵥ f.ofLp := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ' A, ← Matrix.mulVec_mulVec, ← ih]
      funext x
      exact (G.simpleGraph_adjMatrix_mulVec _ x).symm
  have hz (m : ℕ) (hm : m ≤ P.natDegree) :
      ((G.adjacencyLinear ^ m) (WithLp.toLp 2 (Pi.single v 1))) u = 0 := by
    rw [hpows, WithLp.ofLp_toLp, Matrix.mulVec_single_one]
    change (G.simpleGraph.adjMatrix ℝ ^ m) u v = 0
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    let _ : IsEmpty {w : G.simpleGraph.Walk u v | w.length = m} :=
      ⟨fun w => (not_lt_of_ge (G.simpleGraph.dist_le w.val)) (w.property.symm ▸ hm.trans_lt hd)⟩
    simp
  let co : EuclideanSpace ℝ G.Vertex →ₗ[ℝ] ℝ := (PiLp.proj 2 _ u).toLinearMap
  change co (aeval G.adjacencyLinear P _) = 0
  rw [aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  change P.coeff m * ((G.adjacencyLinear ^ m) (WithLp.toLp 2 (Pi.single v 1))) u = 0
  rw [hz m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), mul_zero]

/-- A degree-limited polynomial can distinguish the constant eigenvalue from
all the nonconstant ones by at most the order, if two vertices are still
farther apart than its degree. -/
theorem polynomial_at_valency_le_order_of_lt_dist (G : FiniteCayley) {θ : ℝ}
    (hb : G.HasZeroSumBound θ) (P : ℝ[X]) (hP : ∀ μ : ℝ, |μ| ≤ θ → |P.eval μ| ≤ 1)
    (u v : G.Vertex) (hd : P.natDegree < G.simpleGraph.dist u v) :
    P.eval (G.valency : ℝ) ≤ G.order := by
  let n : ℝ := G.order
  have hn : 0 < n := by dsimp [n]; exact_mod_cast G.order_pos
  let δ : EuclideanSpace ℝ G.Vertex := WithLp.toLp 2 (Pi.single v 1)
  let e : EuclideanSpace ℝ G.Vertex := WithLp.toLp 2 (fun _ => 1)
  have he : G.adjacencyLinear e = (G.valency : ℝ) • e := by
    ext x
    change G.adjacency (fun _ => 1) x = (G.valency : ℝ) * 1
    exact G.adjacency_const _ _
  have hδ : (∑ x, δ x) = 1 := by simp [δ]
  have hδ2 : (∑ x, (δ x)^2) = 1 := by
    simpa only [← hδ] using (show (∑ x, (δ x)^2) = ∑ x, δ x by
      apply Finset.sum_congr rfl
      intro x _; by_cases hh : x = v <;> simp [δ, hh, eq_comm])
  have hzero : δ - n⁻¹ • e ∈ G.zeroSumSpace := by
    rw [G.mem_zeroSumSpace]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change (∑ x, (δ x - n⁻¹ * 1)) = 0
    rw [Finset.sum_sub_distrib, hδ]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change 1 - n * n⁻¹ = 0
    rw [mul_inv_cancel₀ hn.ne', sub_self]
  let z : G.zeroSumSpace := ⟨δ - n⁻¹ • e, hzero⟩
  have hz : ‖z‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖δ - n⁻¹ • e‖ ^ 2 ≤ 1 ^ 2
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ x, (δ x - n⁻¹ * 1)^2) ≤ 1 ^ 2
    simp only [mul_one, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hδ2]
    simp only [← Finset.mul_sum, hδ]
    change 1 - 2 * 1 * n⁻¹ + n * n⁻¹^2 ≤ 1 ^ 2
    have hninv : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
    nlinarith [mul_nonneg (inv_nonneg.mpr hn.le) (zero_le_one : (0:ℝ) ≤ 1),
      congrArg (fun x : ℝ => x * n⁻¹) hninv]
  have hcoordinate : -(aeval G.adjacencyOnZeroSum P z : EuclideanSpace ℝ G.Vertex) u ≤ 1 := by
    calc
      _ ≤ |(aeval G.adjacencyOnZeroSum P z : EuclideanSpace ℝ G.Vertex) u| := neg_le_abs _
      _ ≤ ‖(aeval G.adjacencyOnZeroSum P z : EuclideanSpace ℝ G.Vertex)‖ :=
        by simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le (aeval G.adjacencyOnZeroSum P z : EuclideanSpace ℝ G.Vertex) u
      _ ≤ ‖z‖ := zeroSum_polynomial_contraction G hb P hP z
      _ ≤ 1 := hz
  rw [aeval_on_zeroSum] at hcoordinate
  change -(aeval G.adjacencyLinear P (δ - n⁻¹ • e)) u ≤ 1 at hcoordinate
  rw [map_sub, map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul (p := P) he] at hcoordinate
  change -((aeval G.adjacencyLinear P δ) u - n⁻¹ * (P.eval (G.valency : ℝ) * 1)) ≤ 1 at hcoordinate
  rw [aeval_delta_eq_zero_of_lt_dist G P u v hd, zero_sub, neg_neg, mul_one] at hcoordinate
  have hh : P.eval (G.valency : ℝ) / n ≤ 1 := by simpa [div_eq_inv_mul] using hcoordinate
  simpa only [one_mul] using (div_le_iff₀ hn).mp hh

open Polynomial.Chebyshev

/-- In the nonbipartite Ramanujan case a pair at distance greater than `l`
forces `(√p)^l ≤ 2n`, the numerical step in LPS (5.4). -/
theorem sqrt_pow_le_two_order_of_lt_dist (G : FiniteCayley) {p : ℕ}
    (hp : 1 < p) (hk : G.valency = p + 1) (hb : G.HasZeroSumBound (2 * Real.sqrt p))
    {l : ℕ} (u v : G.Vertex) (hd : l < G.simpleGraph.dist u v) :
    Real.sqrt p ^ l ≤ 2 * G.order := by
  let r : ℝ := Real.sqrt p
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hsq : r ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  let Q : ℝ[X] := (T ℝ l).comp (C ((2*r)⁻¹) * X)
  have hdegree : Q.natDegree = l := by
    simp only [Q, natDegree_comp, natDegree_T, Int.natAbs_natCast,
      natDegree_C_mul_X _ (inv_ne_zero (mul_ne_zero two_ne_zero hr.ne')), mul_one]
  have hQ (t : ℝ) (ht : |t| ≤ 2 * Real.sqrt p) : |Q.eval t| ≤ 1 := by
    let y := (2*r)⁻¹ * t
    have hθ : 0 < 2*r := mul_pos (by norm_num) hr
    have hy : |y| ≤ 1 := by
      change |(2*r)⁻¹ * t| ≤ 1
      rw [abs_mul, abs_inv, abs_of_pos hθ, ← div_eq_inv_mul, div_le_one hθ]
      exact ht
    have heval : Q.eval t = (T ℝ l).eval y := by simp [Q, y, eval_comp]
    rw [heval, ← Real.cos_arccos (abs_le.mp hy).1 (abs_le.mp hy).2, T_real_cos]
    exact Real.abs_cos_le_one _
  have htest := polynomial_at_valency_le_order_of_lt_dist G hb Q hQ u v (hdegree ▸ hd)
  have hk' : (G.valency : ℝ) = p + 1 := by exact_mod_cast hk
  have hparam : (2*r)⁻¹ * (G.valency : ℝ) = Real.cosh (Real.log r) := by
    rw [hk', Real.cosh_eq, Real.exp_neg, Real.exp_log hr, ← hsq]
    field_simp
  have hev : Q.eval (G.valency : ℝ) = Real.cosh ((l : ℝ) * Real.log r) := by
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X, hparam, T_real_cosh, Int.cast_natCast]
  rw [hev, Real.cosh_eq, Real.exp_nat_mul, Real.exp_log hr] at htest
  change r ^ l ≤ 2 * G.order
  linarith [Real.exp_pos (-((l : ℝ) * Real.log r))]

/-- Theorem 5.1, in the branch where the full zero-sum spectrum is Ramanujan.
Here `diam` and `dist` are the standard mathlib invariants of the Cayley graph. -/
theorem diameter_of_zeroSum_ramanujan (G : FiniteCayley) {p : ℕ}
    (hp : 1 < p) (hk : G.valency = p + 1) (hb : G.HasZeroSumBound (2 * Real.sqrt p)) :
    (G.simpleGraph.diam : ℝ) ≤ 2 * Real.log G.order / Real.log p +
      2 * Real.log 2 / Real.log p + 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hn : 1 ≤ (G.order : ℝ) := by exact_mod_cast G.order_pos
  have hlp : 0 < Real.log p := Real.log_pos hp'
  have hln : 0 ≤ Real.log G.order := Real.log_nonneg hn
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨u, v, hv⟩ := G.simpleGraph.exists_dist_eq_diam
  cases hdiam : G.simpleGraph.diam with
  | zero => push_cast; positivity
  | succ l =>
    have hd : l < G.simpleGraph.dist u v := by omega
    have e := sqrt_pow_le_two_order_of_lt_dist G hp hk hb u v hd
    have h := Real.log_le_log (pow_pos (Real.sqrt_pos.mpr (by linarith : 0 < (p:ℝ))) l) e
    rw [Real.log_pow, Real.log_sqrt (Nat.cast_nonneg _), Real.log_mul (by norm_num) (by linarith)] at h
    rw [Nat.cast_succ]
    apply (le_of_mul_le_mul_right (a := Real.log p) _ hlp)
    field_simp [hlp.ne']
    nlinarith

end IntervalsTuran.LPS1988
