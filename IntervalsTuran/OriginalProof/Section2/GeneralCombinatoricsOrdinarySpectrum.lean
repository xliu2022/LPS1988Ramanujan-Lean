/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatorics
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsDiameter
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # Proposition 5.2 from the ordinary nontrivial-eigenvalue definition -/
@[expose] public section
noncomputable section
open scoped Matrix BigOperators Classical
open Polynomial
namespace IntervalsTuran.LPS1988

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem neighbor_sum (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (f : V → ℝ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f y) = ∑ x, k * f x := by
  have hdeg (x : V) : G.degree x = k := hreg x
  calc
    _ = ∑ y, ∑ x ∈ G.neighborFinset y, f y := by
      simp only [SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        if_congr (G.adj_comm _ _) rfl rfl))
    _ = _ := by simp only [Finset.sum_const,SimpleGraph.card_neighborFinset_eq_degree,nsmul_eq_mul,hdeg]

omit [DecidableEq V] in
private theorem edge_relation_of_eigenvector (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (f : V → ℝ) {ε : ℝ} (hsq : ε^2=1)
    (he : G.adjMatrix ℝ *ᵥ f = fun x => (ε * k) * f x) :
    ∀ x y, G.Adj x y → f y = ε*f x := by
  have hsum (x : V) : (∑ y ∈ G.neighborFinset x, f y) = (ε*k)*f x := by
    simpa only [SimpleGraph.adjMatrix_mulVec_apply] using congrFun he x
  have hlocal (x : V) : (∑ y ∈ G.neighborFinset x, (f y - ε*f x)^2) =
      (∑ y ∈ G.neighborFinset x, (f y)^2) - k*(f x)^2 := by
    have heq (y) : (f y-ε*f x)^2 = (f y)^2 - f y*(2*ε*f x) + (ε*f x)^2 := by ring
    simp only [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.sum_mul,
      hsum, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,hreg x,nsmul_eq_mul,mul_pow,hsq,one_mul]
    nlinarith [show ((ε*k)*f x)*(2*ε*f x)=2*k*(f x)^2 by
      calc _ = 2 * ε^2 * k * (f x)^2 := by ring
           _ = _ := by rw [hsq, mul_one]]
  have htot : (∑ x, ∑ y ∈ G.neighborFinset x, (f y-ε*f x)^2) = 0 := by
    simp only [hlocal,Finset.sum_sub_distrib,neighbor_sum G hreg (fun y => (f y)^2),sub_self]
  intro x y hxy
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))).mp
    htot x (Finset.mem_univ x)
  have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx y
    ((G.mem_neighborFinset _ _).mpr hxy)
  nlinarith

omit [Fintype V] [DecidableEq V] in
private theorem constant_of_adjacent {G : SimpleGraph V} (hconn : G.Connected)
    (f : V → ℝ) (h : ∀ x y, G.Adj x y → f y=f x) (x y : V) : f y=f x := by
  obtain ⟨w⟩ := hconn.preconnected x y
  induction w with
  | nil => rfl
  | cons hx w ih => exact ih.trans (h _ _ hx)

omit [Fintype V] [DecidableEq V] in
private theorem bipartite_of_edge_flip {G : SimpleGraph V} (hconn : G.Connected)
    (f : V → ℝ) (hf : f ≠ 0) (h : ∀ x y, G.Adj x y → f y = -f x) :
    G.IsBipartite := by
  have hne (x : V) : f x ≠ 0 := by
    intro hx
    apply hf
    funext y
    have hh := constant_of_adjacent hconn (fun z => |f z|) (fun x y hxy => by simp [h x y hxy]) x y
    simpa [hx] using hh
  refine ⟨SimpleGraph.Coloring.mk (fun x => if 0 < f x then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  rw [h x y hxy]
  rcases lt_or_gt_of_ne (hne x) with hx | hx <;> simp [hx,not_lt.mpr hx.le]

/-- The usual spectral formulation exempts both endpoints of the adjacency
spectrum. Connectedness and nonbipartiteness eliminate both from zero-sum
vectors. -/
theorem zeroSumBound_of_ordinary_spectrum (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (hbi : ¬G.IsBipartite)
    {θ : ℝ} (hθ : 0<θ)
    (hb : ∀ μ : ℝ, Module.End.HasEigenvalue (G.adjMatrix ℝ).toEuclideanLin μ →
      μ≠(k:ℝ) → μ≠-(k:ℝ) → |μ|≤θ) : HasZeroSumAdjacencyBound G θ := by
  intro f hf
  let z : EuclideanSpace ℝ V := WithLp.toLp 2 f
  let A := (G.adjMatrix ℝ).toEuclideanLin
  have hs : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial, G.transpose_adjMatrix])
  let P : ℝ[X] := C θ⁻¹ * X
  have hcontract : ‖aeval A P z‖ ≤ ‖z‖ := by
    apply norm_aeval_le_of_spectral_support A hs P z
    intro i
    let B := hs.eigenvectorBasis rfl
    let w := B i
    let μ := hs.eigenvalues rfl i
    have hw : A w = μ • w := hs.apply_eigenvectorBasis rfl i
    have hn : w ≠ 0 := (hs.hasEigenvector_eigenvectorBasis rfl i).2
    have he : G.adjMatrix ℝ *ᵥ w.ofLp = fun x => μ * w x := congrArg WithLp.ofLp hw
    by_cases hpos : μ = k
    · right
      have he' : G.adjMatrix ℝ *ᵥ w.ofLp = fun x => ((1:ℝ)*k)*w x := by simpa [hpos] using he
      have h := edge_relation_of_eigenvector G hreg w.ofLp (ε:=1) (by norm_num) he'
      let v := Classical.choice (inferInstance : Nonempty V)
      have hc (x : V) : w x = w v := constant_of_adjacent hconn w.ofLp
        (fun x y hxy => by simpa only [one_mul] using h x y hxy) v x
      change B.repr z i=0
      rw [B.repr_apply_apply]
      change inner ℝ w z = 0
      simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial]
      change (∑ x, f x * w x) = 0
      calc _ = ∑ x, f x * w v := Finset.sum_congr rfl (fun x _ => by rw [hc x])
           _ = _ := by rw [←Finset.sum_mul,hf,zero_mul]
    by_cases hneg : μ=-(k:ℝ)
    · exfalso
      apply hbi (bipartite_of_edge_flip hconn w.ofLp (fun hz => hn (by ext x; exact congrFun hz x)) _)
      have he' : G.adjMatrix ℝ *ᵥ w.ofLp = fun x => ((-1:ℝ)*k)*w x := by simpa [hneg] using he
      have hh := edge_relation_of_eigenvector G hreg w.ofLp (ε := -1) (by norm_num) he'
      intro x y hxy; simpa only [neg_one_mul] using hh x y hxy
    · left
      have hh := hb μ (Module.End.hasEigenvalue_of_hasEigenvector (hs.hasEigenvector_eigenvectorBasis rfl i)) hpos hneg
      change |(C θ⁻¹ * X).eval μ| ≤ 1
      rw [eval_mul, eval_C, eval_X, abs_mul,abs_inv,abs_of_pos hθ,←div_eq_inv_mul,div_le_one hθ]
      exact hh
  change ‖aeval A (C θ⁻¹ * X) z‖ ≤ ‖z‖ at hcontract
  rw [map_mul,Module.End.mul_apply,aeval_C,Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply,Module.End.one_apply,aeval_X,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hθ,←div_eq_inv_mul] at hcontract
  have hd := (div_le_iff₀ hθ).mp hcontract
  rw [mul_comm ‖z‖ θ] at hd
  have hAz : (A z).ofLp = (G.adjMatrix ℝ *ᵥ f) := rfl
  have hz : z.ofLp = f := rfl
  simpa only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs,hAz,hz] using hd

private theorem one_lt_regular_degree_of_nonbipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hbi : ¬G.IsBipartite) : 1 < k := by
  by_contra! hk
  have unique_neighbor {x y z : V} (h : G.Adj x y) (h' : G.Adj x z) : y=z := by
    have hc : (G.neighborFinset x).card ≤ 1 := (hreg x).le.trans hk
    exact Finset.card_le_one.mp hc _ ((G.mem_neighborFinset _ _).mpr h) _ ((G.mem_neighborFinset _ _).mpr h')
  let rank := Fintype.equivFin V
  let P (x : V) := ∃ y, G.Adj x y ∧ rank x < rank y
  have hP {x y : V} (h : G.Adj x y) : P x ↔ rank x < rank y := by
    constructor
    · rintro ⟨z,hz,hxz⟩
      exact unique_neighbor hz h ▸ hxz
    · exact fun hh => ⟨y,h,hh⟩
  apply hbi
  refine ⟨SimpleGraph.Coloring.mk (fun x => if P x then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  simp only [show P x ↔ rank x < rank y from hP hxy, show P y ↔ rank y < rank x from hP hxy.symm]
  rcases lt_or_gt_of_ne (rank.injective.ne hxy.ne) with h | h <;> simp [h,not_lt.mpr h.le]

/-- Alon's Proposition 5.2 for an arbitrary connected nonbipartite regular
graph from the standard Ramanujan eigenvalue condition (Definition 1.1). -/
theorem alon_proposition_5_2_of_ordinary_spectrum (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (hbi : ¬G.IsBipartite)
    (hb : ∀ μ : ℝ, Module.End.HasEigenvalue (G.adjMatrix ℝ).toEuclideanLin μ →
      μ≠(k:ℝ) → μ≠-(k:ℝ) → |μ|≤2*Real.sqrt ((k:ℝ)-1)) :
    (G.indepNum:ℝ) ≤ 2*Real.sqrt ((k:ℝ)-1)/k * Fintype.card V ∧
    (k:ℝ)/(2*Real.sqrt ((k:ℝ)-1)) ≤ G.chromaticNumber.toNat := by
  have hk := one_lt_regular_degree_of_nonbipartite G hreg hbi
  apply alon_proposition_5_2 G hk hreg
  have hpr : (1:ℝ)<k := by exact_mod_cast hk
  exact zeroSumBound_of_ordinary_spectrum G hreg hconn hbi (by positivity) hb
end IntervalsTuran.LPS1988
