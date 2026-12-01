module

public import IntervalsTuran.OriginalProof.Section2.HeckeSpectralBridge

/-! Removing known trivial eigenvectors in the two branches of LPS Theorem 4.1. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Asymptotics
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct
open Hecke

theorem polynomial_eval_neg (p x : ℝ) (n : ℕ) :
    (polynomial p n).eval (-x) = (-1 : ℝ)^n * (polynomial p n).eval x := by
  change (lpsHeckePolynomial ℝ p n).eval (-x) = _ * (lpsHeckePolynomial ℝ p n).eval x
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [lpsHeckePolynomial_eval_add_two, lpsHeckePolynomial_eval_add_two, h₀, h₁,
      pow_succ (-1 : ℝ) n, pow_add]
    ring

theorem eval_even_neg_degree (p : ℝ) (n : ℕ) :
    (polynomial p (2*n)).eval (-(p+1)) = ∑ k ∈ Finset.range (2*n+1),p^k := by
  rw [polynomial_eval_neg, pow_mul (-1 : ℝ)]
  norm_num [polynomial, lpsHeckePolynomial_eval_add_one_eq_geomSum]

/-- An estimate for the sum of the remaining even Chebyshev moments
bounds each individual remaining eigenvalue. Multiplicity is retained. -/
theorem abs_le_of_exceptional_trace {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (hp : 0<p) (μ : I → ℝ) (E : Finset I)
    (hres : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      |(∑ i, (polynomial p (2*n)).eval (μ i)) -
        ∑ i ∈ E, (polynomial p (2*n)).eval (μ i)| ≤
        C * (((2*n+1 : ℕ) : ℝ)*p^n)) :
    ∀ i ∉ E, |μ i| ≤ 2*Real.sqrt p := by
  classical
  obtain ⟨C,hC,hbound⟩ := hres
  let J := {i : I // i ∈ Eᶜ}
  have hsum (n : ℕ) :
      (∑ j : J, (polynomial p (2*n)).eval (μ j.1)) =
      (∑ i, (polynomial p (2*n)).eval (μ i)) -
        ∑ i ∈ E, (polynomial p (2*n)).eval (μ i) := by
    rw [Finset.sum_coe_sort Eᶜ (fun i => (polynomial p (2*n)).eval (μ i))]
    exact eq_sub_of_add_eq (by simpa [add_comm] using
      (Finset.sum_add_sum_compl E (fun i => (polynomial p (2*n)).eval (μ i))))
  have hgrowth : ∀ t : ℝ, Real.sqrt p < t →
      (fun n : ℕ => ∑ j : J, (polynomial p (2*n)).eval (μ j.1)) =O[atTop]
        fun n : ℕ => t^(2*n) := by
    intro t ht
    have hle : (fun n : ℕ => ∑ j : J, (polynomial p (2*n)).eval (μ j.1)) =O[atTop]
        fun n : ℕ => C * (((2*n+1 : ℕ):ℝ)*p^n) := by
      apply isBigO_of_le atTop
      intro n
      rw [hsum, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact hbound n
    exact hle.trans ((odd_mul_pow_isBigO_evenPow hp.le ht).const_mul_left C)
  intro i hi
  exact abs_le_of_evenGrowth hp
    (evenGrowth_of_sum_growth hp (fun j : J => μ j.1) hgrowth ⟨i,Finset.mem_compl.mpr hi⟩)

end IntervalsTuran.OriginalProof.Section2.LabelledHecke
