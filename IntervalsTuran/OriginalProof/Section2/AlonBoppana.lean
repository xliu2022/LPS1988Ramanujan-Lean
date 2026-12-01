/-
The trace proof of Alon–Boppana (LPS 1988, Prop. 4.2), with arbitrary
fixed exceptional eigenvalue indices. The bound is uniform in the graph.
-/
module
public import IntervalsTuran.OriginalProof.Section2.TreeWalkMoments
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Filter Finset Matrix
open scoped Topology
noncomputable section
namespace IntervalsTuran.LPS1988

private lemma exists_strict_catalan_moment {b : ℕ} (hb : 0 < b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 2 * Real.sqrt b) :
    ∃ t : ℕ, r^(2*t) < (b : ℝ)^t * catalan t := by
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  let u : ℝ := r^2 / (4*b)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    apply (div_lt_one (by positivity : (0:ℝ) < 4*b)).mpr
    nlinarith [Real.sq_sqrt hbR.le, sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hbR] : -(2*Real.sqrt b)<r) hr]
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hu0 hu1
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hu0 hu1
  have hlim : Tendsto (fun t : ℕ => ((2*t+1 : ℝ)*(t+1)) * u^t) atTop (𝓝 0) := by
    convert ((h2.const_mul 2).add (h1.const_mul 3)).add h0 using 1 <;> norm_num <;> funext n <;> ring
  obtain ⟨t, ht⟩ := (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1)).exists
  refine ⟨t, ?_⟩
  have hbal := Nat.four_pow_le_two_mul_add_one_mul_centralBinom t
  rw [← succ_mul_catalan_eq_centralBinom] at hbal
  have hbound : (4:ℝ)^t ≤ (2*t+1) * ((t+1)*catalan t) := by exact_mod_cast hbal
  have hrp : ((2*t+1 : ℝ)*(t+1))*r^(2*t) < (4*b : ℝ)^t := by
    change ((2*t+1 : ℝ)*(t+1)) * (r^2/(4*b))^t < 1 at ht
    rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at ht
    simpa only [pow_mul] using ht
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2*t+1 : ℝ)*(t+1))
  have hj := mul_le_mul_of_nonneg_right hbound (pow_nonneg hbR.le t)
  rw [mul_pow] at hrp
  nlinarith only [hm,hj,hrp]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] in
theorem adjacency_hermitian : (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- Real adjacency eigenvalues counted with multiplicity. -/
def adjacencyEigenvalues : V → ℝ := (adjacency_hermitian G).eigenvalues

theorem trace_adjacency_pow (n : ℕ) :
    (G.adjMatrix ℝ ^ n).trace = ∑ i, (adjacencyEigenvalues G i)^n := by
  let h := adjacency_hermitian G
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  simp [adjacencyEigenvalues]

theorem adjacency_eigenvalue_le_degree {d : ℕ} (hd : G.IsRegularOfDegree d) (i : V) :
    |adjacencyEigenvalues G i| ≤ d := by
  let h := adjacency_hermitian G
  let f : V → ℝ := h.eigenvectorBasis i
  have hne : ∃ v, f v ≠ 0 := by
    by_contra! hz
    apply h.eigenvectorBasis.orthonormal.ne_zero i
    ext v
    exact hz v
  obtain ⟨v, hv⟩ := hne
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun v => |f v|) ⟨v, Finset.mem_univ _⟩
  have hpos := (abs_pos.mpr hv).trans_le (hx v (mem_univ _))
  have he := congrFun (h.mulVec_eigenvectorBasis i) x
  change (G.adjMatrix ℝ *ᵥ f) x = adjacencyEigenvalues G i * f x at he
  rw [G.adjMatrix_mulVec_apply] at he
  apply (le_of_mul_le_mul_right · hpos)
  calc
    |adjacencyEigenvalues G i| * |f x| = |∑ z ∈ G.neighborFinset x, f z| := by rw [he, abs_mul]
    _ ≤ ∑ z ∈ G.neighborFinset x, |f z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ G.neighborFinset x, |f x| := sum_le_sum fun z _ => hx z (mem_univ _)
    _ = _ := by simp [hd x, nsmul_eq_mul]

/-- Uniform Alon–Boppana, allowing any fixed number of exceptional
eigenvalue indices. In particular the extreme trivial eigenvalues of a
connected regular graph may both be deleted. -/
theorem alon_boppana {b : ℕ} (hb : 0 < b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 2*Real.sqrt b) (K : ℕ) :
    ∃ N : ℕ, ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.IsRegularOfDegree (b+1) → N ≤ Fintype.card W →
      ∀ S : Finset W, S.card ≤ K → ∃ i ∉ S, r < |adjacencyEigenvalues H i| := by
  obtain ⟨t, ht⟩ := exists_strict_catalan_moment hb hr0 hr
  let gap : ℝ := (b : ℝ)^t*catalan t - r^(2*t)
  have hgap : 0 < gap := sub_pos.mpr ht
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ)*((b+1 : ℕ) : ℝ)^(2*t)/gap)
  refine ⟨N, ?_⟩
  intro W _ _ H _ hreg hn S hs
  by_contra! hall
  have hnR : (N : ℝ) ≤ Fintype.card W := by exact_mod_cast hn
  have hbig := (div_lt_iff₀ hgap).mp (lt_of_lt_of_le hN hnR)
  have hlo := catalan_le_normalized_trace H hreg t
  rw [trace_adjacency_pow] at hlo
  let E := adjacencyEigenvalues H
  have hu (i : W) : E i ^(2*t) ≤ r^(2*t) + (if i ∈ S then ((b+1 : ℕ) : ℝ)^(2*t) else 0) := by
    rw [← Even.pow_abs (even_two_mul t)]
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]
      exact le_trans (pow_le_pow_left₀ (abs_nonneg _) (adjacency_eigenvalue_le_degree H hreg i) _)
        (le_add_of_nonneg_left (pow_nonneg hr0 _))
    · simpa only [hi, ite_false, add_zero] using pow_le_pow_left₀ (abs_nonneg _) (hall i hi) (2*t)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_mem, univ_inter, E] at hsum
  have hk : (S.card : ℝ) ≤ K := by exact_mod_cast hs
  have hpow : 0 ≤ ((b+1 : ℕ) : ℝ)^(2*t) := by positivity
  have hsl := mul_le_mul_of_nonneg_right hk hpow
  dsimp [gap] at hbig
  linarith

end IntervalsTuran.LPS1988
