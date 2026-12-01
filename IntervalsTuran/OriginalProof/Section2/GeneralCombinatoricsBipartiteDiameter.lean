/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsDiameter
public import IntervalsTuran.OriginalProof.Section2.SpectralExtremalEigenvalues

/-! # The two exceptional eigenspaces in the bipartite diameter argument
A bipartite Ramanujan graph has both `k` and `-k` as exceptional eigenvalues.
Both exceptional components must be subtracted from a point mass. Matching
the parity of the test polynomial to a pair of vertices then gives the
bipartite estimate `diam ≤ 2 log_p n + 2`.
-/
@[expose] public section
open scoped BigOperators Matrix
open Polynomial IntervalsTuran.Spectral
namespace IntervalsTuran.LPS1988

private theorem bipartite_contraction (G : FiniteCayley) {θ : ℝ}
    (hb : G.HasNontrivialEigenvalueBound θ) (hg : Subgroup.closure (G.generators : Set G.Vertex) = ⊤)
    (σ : G.Vertex → ℝ) (hsq : ∀ u, (σ u)^2 = 1)
    (hflip : ∀ u s, s ∈ G.generators → σ (u*s) = -σ u)
    (P : ℝ[X]) (hP : ∀ μ : ℝ, |μ| ≤ θ → |P.eval μ| ≤ 1)
    (z : G.zeroSumSpace) (hz : ∑ u, σ u * (z : EuclideanSpace ℝ G.Vertex) u = 0) :
    ‖aeval G.adjacencyOnZeroSum P z‖ ≤ ‖z‖ := by
  let A := G.adjacencyOnZeroSum
  let hs := G.adjacencyOnZeroSum_isSymmetric
  apply norm_aeval_le_of_spectral_support A hs P z
  intro i
  let b := hs.eigenvectorBasis rfl
  let μ := hs.eigenvalues rfl i
  let w : G.zeroSumSpace := b i
  let f : G.Vertex → ℝ := fun u => (w : EuclideanSpace ℝ G.Vertex) u
  have hn : f ≠ 0 := by
    intro h
    apply (hs.hasEigenvector_eigenvectorBasis rfl i).2
    apply Subtype.ext
    ext u; exact congrFun h u
  have he : G.adjacency f = fun u => μ * f u := by
    funext u
    exact congrArg (fun z : G.zeroSumSpace => (z : EuclideanSpace ℝ G.Vertex) u)
      (hs.apply_eigenvectorBasis rfl i)
  have hpos : μ ≠ G.valency := by
    intro h
    rw [h] at he
    exact hn (G.zero_of_zeroSum_valency_eigenvector hg f w.property he)
  by_cases hneg : μ = -(G.valency : ℝ)
  · right
    have hf : ∀ u s, s ∈ G.generators → f (u*s) = -f u := by
      rw [hneg] at he
      simpa only [neg_one_mul] using G.generator_relation_of_signed_eigenvector f
        (ε := -1) (by norm_num) (by simpa only [neg_one_mul] using he)
    have hc := G.eq_const_of_generators_invariant hg (fun x => σ x * f x)
      (fun u s h => by simp only [hflip u s h, hf u s h, neg_mul_neg])
    let c := σ 1 * f 1
    have hw (u) : f u = c * σ u := by
      have h : σ u * f u = c := hc u
      calc
        f u = (σ u)^2 * f u := by rw [hsq, one_mul]
        _ = (σ u * f u) * σ u := by ring
        _ = _ := by rw [h]
    change b.repr z i = 0
    rw [b.repr_apply_apply]
    change inner ℝ (w : EuclideanSpace ℝ G.Vertex) (z : EuclideanSpace ℝ G.Vertex) = 0
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    calc
      _ = ∑ u, c * (σ u * (z : EuclideanSpace ℝ G.Vertex) u) := by
        apply Finset.sum_congr rfl
        intro u _
        change (z : EuclideanSpace ℝ G.Vertex) u * f u = _
        rw [hw]; ring
      _ = _ := by rw [← Finset.mul_sum, hz, mul_zero]
  · exact Or.inl (hP μ (hb μ f hn hpos hneg he))

/-- The parity-sensitive polynomial kernel estimate: both exceptional
characters contribute, with the appropriate sign on the two endpoints. -/
theorem bipartite_polynomial_test (G : FiniteCayley) {θ : ℝ}
    (hb : G.HasNontrivialEigenvalueBound θ) (hg : Subgroup.closure (G.generators : Set G.Vertex) = ⊤)
    (hk : 0 < G.valency) (σ : G.Vertex → ℝ) (hsq : ∀ u, (σ u)^2 = 1)
    (hflip : ∀ u s, s ∈ G.generators → σ (u*s) = -σ u)
    (P : ℝ[X]) (hP : ∀ μ : ℝ, |μ| ≤ θ → |P.eval μ| ≤ 1)
    (u v : G.Vertex) (hd : P.natDegree < G.simpleGraph.dist u v) :
    P.eval (G.valency : ℝ) + σ u * σ v * P.eval (-(G.valency : ℝ)) ≤ G.order := by
  let n : ℝ := G.order
  have hn : 0 < n := by dsimp [n]; exact_mod_cast G.order_pos
  have hs : (∑ x, σ x) = 0 := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hk
    have he := G.sum_right_translate σ t
    simp only [hflip _ t ht, Finset.sum_neg_distrib] at he
    linarith
  let δ : EuclideanSpace ℝ G.Vertex := WithLp.toLp 2 (Pi.single v 1)
  let e : EuclideanSpace ℝ G.Vertex := WithLp.toLp 2 (fun _ => 1)
  let t : EuclideanSpace ℝ G.Vertex := WithLp.toLp 2 σ
  let b : EuclideanSpace ℝ G.Vertex := e + σ v • t
  have hbval (x) : b x = 1 + σ v * σ x := rfl
  have hbv : b v = 2 := by rw [hbval, ← sq, hsq]; norm_num
  have hsumB : (∑ x, b x) = n := by
    simp only [hbval, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.mul_sum, hs, mul_zero, add_zero, mul_one]; rfl
  have hsumSB : (∑ x, σ x * b x) = n * σ v := by
    calc
      _ = ∑ x, (σ x + σ v) := by
        apply Finset.sum_congr rfl
        intro x _; rw [hbval]; nlinarith [congrArg (fun a : ℝ => σ v * a) (hsq x)]
      _ = _ := by simp only [Finset.sum_add_distrib, hs, zero_add, Finset.sum_const,
                            Finset.card_univ, nsmul_eq_mul]; rfl
  have hsumBB : (∑ x, (b x)^2) = 2*n := by
    calc
      _ = ∑ x, 2*b x := by
        apply Finset.sum_congr rfl
        intro x _; rw [hbval]; nlinarith [show (σ v)^2 * (σ x)^2 = 1 by rw [hsq, hsq, mul_one]]
      _ = _ := by rw [← Finset.mul_sum, hsumB]
  have hdtest (f : G.Vertex → ℝ) : ∑ x, f x * δ x = f v := by
    simp [δ, Pi.single_apply, mul_ite]
  have hdelta : δ v = 1 := by simp [δ]
  have hδ : (∑ x, δ x) = 1 := by simp [δ]
  let zz := δ - n⁻¹ • b
  have hzval (x : G.Vertex) : zz x = δ x - n⁻¹*b x := rfl
  have hz0 : zz ∈ G.zeroSumSpace := by
    rw [G.mem_zeroSumSpace]
    simp only [hzval, Finset.sum_sub_distrib, ← Finset.mul_sum, hδ, hsumB, inv_mul_cancel₀ hn.ne', sub_self]
  let z : G.zeroSumSpace := ⟨zz, hz0⟩
  have hzσ : ∑ x, σ x * (z : EuclideanSpace ℝ G.Vertex) x = 0 := by
    change (∑ x, σ x * zz x) = 0
    simp only [hzval, mul_sub, Finset.sum_sub_distrib, hdtest,
      show ∀ x, σ x * (n⁻¹ * b x) = n⁻¹ * (σ x * b x) by intro x; ring,
      ← Finset.mul_sum, hsumSB]
    rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul, sub_self]
  have hzNorm : ‖z‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖zz‖^2 ≤ 1^2
    rw [EuclideanSpace.real_norm_sq_eq]
    have hpoint (x : G.Vertex) : (zz x)^2 = δ x * δ x - (2*n⁻¹) * (b x * δ x) + n⁻¹^2 * (b x)^2 := by
      rw [hzval]; ring
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdtest,
      hdelta, hbv, hsumBB]
    have hr := congrArg (fun a : ℝ => a*n⁻¹) (mul_inv_cancel₀ hn.ne')
    nlinarith [inv_nonneg.mpr hn.le]
  have he : G.adjacencyLinear e = (G.valency : ℝ) • e := by
    ext x; exact G.adjacency_const 1 x
  have ht : G.adjacencyLinear t = (-(G.valency : ℝ)) • t := by
    ext x
    change ∑ s ∈ G.generators, σ (x*s) = -(G.valency : ℝ)*σ x
    calc
      _ = ∑ _s ∈ G.generators, -σ x := Finset.sum_congr rfl (fun s h => hflip x s h)
      _ = _ := by simp [FiniteCayley.valency]
  have hcoord : -(aeval G.adjacencyOnZeroSum P z : EuclideanSpace ℝ G.Vertex) u ≤ 1 := calc
    _ ≤ |(aeval G.adjacencyOnZeroSum P z : EuclideanSpace ℝ G.Vertex) u| := neg_le_abs _
    _ ≤ ‖(aeval G.adjacencyOnZeroSum P z : EuclideanSpace ℝ G.Vertex)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (aeval G.adjacencyOnZeroSum P z : EuclideanSpace ℝ G.Vertex) u
    _ ≤ ‖z‖ := bipartite_contraction G hb hg σ hsq hflip P hP z hzσ
    _ ≤ 1 := hzNorm
  rw [aeval_on_zeroSum] at hcoord
  change -(aeval G.adjacencyLinear P (δ - n⁻¹ • (e + σ v • t))) u ≤ 1 at hcoord
  rw [map_sub, map_smul, map_add, map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul (p := P) he,
    Module.End.aeval_apply_of_mem_apply_eq_smul (p := P) ht] at hcoord
  change -((aeval G.adjacencyLinear P δ) u - n⁻¹ *
    (P.eval (G.valency : ℝ) * 1 + σ v * (P.eval (-(G.valency : ℝ)) * σ u))) ≤ 1 at hcoord
  rw [aeval_delta_eq_zero_of_lt_dist G P u v hd, zero_sub, neg_neg, mul_one] at hcoord
  have hr := (div_le_iff₀ hn).mp (show (P.eval (G.valency : ℝ) +
    σ v * (P.eval (-(G.valency:ℝ)) * σ u)) / n ≤ 1 by simpa [div_eq_inv_mul] using hcoord)
  change _ ≤ n; linarith only [hr, mul_comm (σ u) (σ v),
    show σ v * (P.eval (-(G.valency:ℝ)) * σ u) = σ u * σ v * P.eval (-(G.valency:ℝ)) by ring]

private theorem sign_of_walk (G : FiniteCayley) (σ : G.Vertex → ℝ)
    (hflip : ∀ u s, s ∈ G.generators → σ (u*s) = -σ u)
    {u v : G.Vertex} (w : G.simpleGraph.Walk u v) : σ v = (-1 : ℝ)^w.length * σ u := by
  induction w with
  | nil => simp
  | @cons x y z h w ih =>
    have hy : σ y = -σ x := by
      simpa only [mul_inv_cancel_left] using hflip x (x⁻¹*y) h
    rw [ih, hy, SimpleGraph.Walk.length_cons, pow_succ]; ring

open Polynomial.Chebyshev

/-- On a bipartite Ramanujan graph, the degree `d-2` polynomial matches
the parity of a geodesic of length `d` and counts both exceptional terms. -/
theorem bipartite_diameter_bound (G : FiniteCayley) {p : ℕ} (hp : 1 < p)
    (hk : G.valency = p+1) (hb : G.HasNontrivialEigenvalueBound (2 * Real.sqrt p))
    (hg : Subgroup.closure (G.generators : Set G.Vertex) = ⊤) (hbi : G.HasBipartiteSign) :
    (G.simpleGraph.diam : ℝ) ≤ 2 * Real.log G.order / Real.log p + 2 := by
  obtain ⟨σ,hunit,hflip⟩ := hbi
  have hs (x) : (σ x)^2 = 1 := by rcases hunit x with h | h <;> rw [h] <;> norm_num
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hn : 1 ≤ (G.order:ℝ) := by exact_mod_cast G.order_pos
  have hlp := Real.log_pos hp'
  have hln := Real.log_nonneg hn
  obtain ⟨u,v, hdist⟩ := G.simpleGraph.exists_dist_eq_diam
  cases hd : G.simpleGraph.diam with
  | zero => push_cast; positivity
  | succ m => cases m with
    | zero => push_cast; linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hln) hlp.le]
    | succ l =>
      let r := Real.sqrt (p : ℝ)
      have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr2 : r ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
      let Q : ℝ[X] := (T ℝ l).comp (C ((2*r)⁻¹) * X)
      have hy : 0 < 2*r := by positivity
      have hdegree : Q.natDegree = l := by
        simp only [Q, natDegree_comp, natDegree_T, Int.natAbs_natCast,
          natDegree_C_mul_X _ (inv_ne_zero hy.ne'), mul_one]
      have hQ (t : ℝ) (ht : |t| ≤ 2 * Real.sqrt p) : |Q.eval t| ≤ 1 := by
        have harg : |(2*r)⁻¹*t| ≤ 1 := by
          rw [abs_mul, abs_inv, abs_of_pos hy, ← div_eq_inv_mul, div_le_one hy]; exact ht
        simp only [Q, eval_comp, eval_mul, eval_C, eval_X]
        rw [← Real.cos_arccos (abs_le.mp harg).1 (abs_le.mp harg).2, T_real_cos]
        exact Real.abs_cos_le_one _
      have hδ : G.simpleGraph.dist u v = l+2 := by omega
      have hreach : G.simpleGraph.Reachable u v := by
        by_contra h; have he := G.simpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr h)
        omega
      obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
      have hpar : σ u * σ v = (-1:ℝ)^l := by
        obtain h := sign_of_walk G σ hflip w
        rw [hw,hδ,pow_add] at h
        calc σ u * σ v = (-1:ℝ)^l * (σ u)^2 := by rw [h]; ring
             _ = _ := by rw [hs,mul_one]
      have hneg : Q.eval (-(G.valency : ℝ)) = (-1:ℝ)^l * Q.eval (G.valency:ℝ) := by
        simp only [Q,eval_comp,eval_mul,eval_C,eval_X,mul_neg,T_eval_neg,Int.cast_negOnePow_natCast]
      have ht := bipartite_polynomial_test G hb hg (by rw [hk]; omega) σ hs hflip Q hQ u v (by omega)
      rw [hpar,hneg,←mul_assoc,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at ht
      have hk' : (G.valency:ℝ) = p+1 := by exact_mod_cast hk
      have hparam : (2*r)⁻¹ * (G.valency:ℝ) = Real.cosh (Real.log r) := by
        rw [hk', Real.cosh_eq, Real.exp_neg, Real.exp_log hr, ← hr2]; field_simp
      have hev : Q.eval (G.valency:ℝ) = Real.cosh ((l:ℝ) * Real.log r) := by
        simp only [Q,eval_comp,eval_mul,eval_C,eval_X,hparam,T_real_cosh,Int.cast_natCast]
      rw [hev,Real.cosh_eq,Real.exp_nat_mul,Real.exp_log hr] at ht
      have hpow : r^l ≤ G.order := by linarith [Real.exp_pos (-((l:ℝ)*Real.log r))]
      have hlog := Real.log_le_log (pow_pos hr l) hpow
      change Real.log (Real.sqrt (p:ℝ)^l) ≤ _ at hlog
      rw [Real.log_pow,Real.log_sqrt (Nat.cast_nonneg _)] at hlog
      push_cast
      apply (le_of_mul_le_mul_right (a := Real.log p) _ hlp)
      field_simp [hlp.ne']; nlinarith

end IntervalsTuran.LPS1988
