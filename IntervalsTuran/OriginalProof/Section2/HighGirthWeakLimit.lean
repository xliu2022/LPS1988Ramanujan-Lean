module
public import IntervalsTuran.OriginalProof.Section2.HighGirthMoments
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Weak convergence of the empirical adjacency spectra of regular graphs of increasing girth. -/
@[expose] public section
noncomputable section
open scoped BigOperators Topology Polynomial
open Filter MeasureTheory
namespace IntervalsTuran.LPS1988

variable {V : ℕ → Type*} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  [∀ j, DecidableEq (V j)] (G : (j : ℕ) → SimpleGraph (V j))
  [∀ j, DecidableRel (G j).Adj]

/-- Each adjacency eigenvalue occurs with its algebraic multiplicity. -/
def spectralAverage (j : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ i, f (adjacencyEigenvalues (G j) i)) / Fintype.card (V j)

private theorem support_integrable {a d : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc a d) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := a) (b := d))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

variable {b : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem polynomial_average_eventually (hreg : ∀ j, (G j).IsRegularOfDegree (b+1))
    (hg : ∀ n : ℕ, ∀ᶠ j in atTop, ∀ (a : V j) (c : (G j).Walk a a), c.IsCycle → n < c.length)
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (-((b:ℝ)+1)) ((b:ℝ)+1))
    (hm : ∀ k : ℕ, ∫ x : ℝ, x^k ∂μ = treeEntry b k 0)
    (P : ℝ[X]) : ∀ᶠ j in atTop, spectralAverage G j P.eval = ∫ x, P.eval x ∂μ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp,hq] with j hj hk
    simpa only [spectralAverage, Polynomial.eval_add, Finset.sum_add_distrib, add_div,
      integral_add (support_integrable hs p.continuous) (support_integrable hs q.continuous)]
      using congrArg₂ (· + ·) hj hk
  | monomial n a =>
    filter_upwards [hg n] with j hj
    have hpos : (Fintype.card (V j) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [spectralAverage,Polynomial.eval_monomial,← Finset.mul_sum,integral_const_mul,hm,
      spectral_moment_eq_tree (G j) (hreg j) n hj]
    field_simp

/-- Prop. 4.3 in test-function form, for the compactly supported probability measure
whose moments count walks on the regular tree. -/
theorem high_girth_weak_limit (hreg : ∀ j, (G j).IsRegularOfDegree (b+1))
    (hg : ∀ n : ℕ, ∀ᶠ j in atTop, ∀ (a : V j) (c : (G j).Walk a a), c.IsCycle → n < c.length)
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (-((b:ℝ)+1)) ((b:ℝ)+1))
    (hm : ∀ k : ℕ, ∫ x : ℝ, x^k ∂μ = treeEntry b k 0)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun j => spectralAverage G j f) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-((b:ℝ)+1)) ((b:ℝ)+1) f
    hf.continuousOn (ε/3) (by positivity)
  filter_upwards [polynomial_average_eventually G hreg hg hs hm P] with j hj
  have hel (i : V j) : adjacencyEigenvalues (G j) i ∈ Set.Icc (-((b:ℝ)+1)) ((b:ℝ)+1) := by
    simpa using (abs_le.mp (adjacency_eigenvalue_le_degree (G j) (hreg j) i))
  have hc : (0:ℝ) < Fintype.card (V j) := by exact_mod_cast Fintype.card_pos
  have hav : |spectralAverage G j P.eval - spectralAverage G j f| ≤ ε/3 := by
    rw [spectralAverage,spectralAverage,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hc]
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ ∑ i : V j, |P.eval (adjacencyEigenvalues (G j) i) - f (adjacencyEigenvalues (G j) i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : V j, ε/3 := Finset.sum_le_sum fun i _ => (hP _ (hel i)).le
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hint : |(∫ x, P.eval x ∂μ) - ∫ x, f x ∂μ| ≤ ε/3 := by
    rw [← integral_sub (support_integrable hs P.continuous) (support_integrable hs hf)]
    calc
      _ ≤ ∫ x, |P.eval x - f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x : ℝ, ε/3 ∂μ := by
        apply integral_mono_ae ((support_integrable hs (P.continuous.sub hf)).abs) (integrable_const _)
        filter_upwards [hs] with x hx using (hP x hx).le
      _ = _ := by simp
  rw [Real.dist_eq]
  have hh := abs_sub_le (spectralAverage G j f) (spectralAverage G j P.eval) (∫ x, f x ∂μ)
  rw [hj] at hh hav
  rw [abs_sub_comm (∫ x, P.eval x ∂μ)] at hav
  linarith
end IntervalsTuran.LPS1988
