/- The Lebesgue density in Proposition 4.3, including degree two. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace IntervalsTuran.LPS1988

/-- The spectral radius of the infinite (b+1)-regular tree. -/
def treeRadius (b : ℕ) : ℝ := 2 * √(b : ℝ)

/-- Kesten–McKay density for degree b+1. Lean's real square root and division
assign zero off the support and at both endpoints, including for b = 1. -/
def kestenMcKayDensity (b : ℕ) (x : ℝ) : ℝ :=
  ((b : ℝ) + 1) * √(4*(b : ℝ) - x^2) / (2*π*(((b : ℝ)+1)^2 - x^2))

/-- Lebesgue measure with the density from LPS Proposition 4.3 on its support. -/
def kestenMcKayMeasure (b : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (-(treeRadius b)) (treeRadius b))).withDensity
    (fun x => ENNReal.ofReal (kestenMcKayDensity b x))

/-- Real angular weight at y = cos θ. For b=1 the angular law is uniform. -/
def kestenAngularWeight (b : ℕ) (y : ℝ) : ℝ :=
  if b = 1 then 1 else
    (2*(b : ℝ)*((b : ℝ)+1)*(1-y^2))/(((b : ℝ)+1)^2-4*(b : ℝ)*y^2)

theorem treeRadius_sq (b : ℕ) : treeRadius b ^ 2 = 4*(b : ℝ) := by
  unfold treeRadius
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem kestenMcKayDensity_nonneg (b : ℕ) (x : ℝ) : 0 ≤ kestenMcKayDensity b x := by
  unfold kestenMcKayDensity
  by_cases h : 4*(b:ℝ) ≤ x^2
  · simp [Real.sqrt_eq_zero_of_nonpos (by linarith : 4*(b:ℝ) - x^2 ≤ 0)]
  · have : 0 ≤ ((b:ℝ)+1)^2 - x^2 := by nlinarith [sq_nonneg ((b:ℝ)-1)]
    positivity

theorem kestenMcKayDensity_measurable (b : ℕ) : Measurable (kestenMcKayDensity b) := by
  unfold kestenMcKayDensity
  fun_prop

theorem kestenMcKayMeasure_ae_mem (b : ℕ) :
    ∀ᵐ x ∂kestenMcKayMeasure b, x ∈ Icc (-(treeRadius b)) (treeRadius b) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
  exact ⟨hx.1.le, hx.2⟩

theorem integral_kestenMcKayMeasure (b : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂kestenMcKayMeasure b =
      ∫ x in -(treeRadius b)..treeRadius b, kestenMcKayDensity b x * f x := by
  have hb : 0 ≤ treeRadius b := by unfold treeRadius; positivity
  rw [intervalIntegral.integral_of_le (by linarith), kestenMcKayMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x : ℝ => ENNReal.ofReal (kestenMcKayDensity b x))
      (ENNReal.measurable_ofReal.comp (kestenMcKayDensity_measurable b)) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (kestenMcKayDensity_nonneg _ _), smul_eq_mul]

private theorem rescaled_density (b : ℕ) (hb : 0 < b) (y : ℝ) :
    treeRadius b * kestenMcKayDensity b (treeRadius b*y) =
      π⁻¹ * kestenAngularWeight b y * (√(1-y^2))⁻¹ := by
  let R := treeRadius b
  have hR : 0 < R := by dsimp [R,treeRadius]; positivity
  have hR2 : R^2 = 4*(b:ℝ) := treeRadius_sq b
  have hs : √(4*(b:ℝ) - (R*y)^2) = R*√(1-y^2) := by
    rw [show 4*(b:ℝ) - (R*y)^2 = R^2*(1-y^2) by rw [← hR2]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]
  change R * (((b:ℝ)+1)*√(4*(b:ℝ)-(R*y)^2)/(2*π*(((b:ℝ)+1)^2-(R*y)^2))) = _
  rw [hs, mul_pow R y, hR2]
  by_cases hy : 0 < 1-y^2
  · have hr := Real.sq_sqrt hy.le
    have hz := (Real.sqrt_pos.mpr hy).ne'
    by_cases hb1 : b=1
    · subst b
      norm_num [kestenAngularWeight] at *
      field_simp [Real.pi_ne_zero]
      rw [hR2,hr, mul_div_assoc, div_self (by linarith [hr, sq_pos_of_ne_zero hz] : 1 - y^2 ≠ 0)]
      ring
    · rw [kestenAngularWeight, ite_eq_right hb1]
      have hd : 0 < ((b:ℝ)+1)^2 - 4*(b:ℝ)*y^2 := by
        have hpos : 0 < 4*(b:ℝ)*(1-y^2) := by positivity
        nlinarith [sq_nonneg ((b:ℝ)-1)]
      field_simp [Real.pi_ne_zero,hd.ne']
      rw [hR2,hr]
      ring
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hy)]
    simp

theorem kestenAngularWeight_continuousOn (b : ℕ) (hb : 0 < b) :
    ContinuousOn (kestenAngularWeight b) (Icc (-1) 1) := by
  unfold kestenAngularWeight
  by_cases h1 : b=1
  · simp only [ite_eq_left h1]; exact continuousOn_const
  · simp only [ite_eq_right h1]
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro y hy
    have hpos : 0 < (b:ℝ)-1 := by exact_mod_cast (show 0 < (b:ℤ)-1 by omega)
    have hleft : 0 ≤ 1+y := by linarith [hy.1]
    have hright : 0 ≤ 1-y := by linarith [hy.2]
    have hle : 0 ≤ 1-y^2 := by nlinarith [mul_nonneg hleft hright]
    have hnon : 0 ≤ 4*(b:ℝ)*(1-y^2) := by positivity
    nlinarith [sq_pos_of_pos hpos]

/-- Passing between full-circle and half-circle cos integrals removes a factor two. -/
private theorem circleAverage_realPart (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1)) :
    circleAverage (fun z : ℂ => g z.re) 0 1 =
      π⁻¹*(∫ θ in 0..π, g (Real.cos θ)) := by
  have hc : Continuous (fun θ => g (Real.cos θ)) :=
    hg.comp_continuous Real.continuous_cos fun x => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hmid : (∫ θ in π..2*π, g (Real.cos θ)) = ∫ θ in 0..π, g (Real.cos θ) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π)
      (fun θ => g (Real.cos θ)) (2*π)
    simp only [Real.cos_two_pi_sub, sub_zero, show 2*π-π=π by ring] at h
    exact h.symm
  rw [circleAverage_def]
  simp only [circleMap_zero_re,one_mul,smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),hmid]
  field_simp [Real.pi_ne_zero]
  ring

/-- Against any continuous test function, the paper's density equals the
real angular integral on the unit circle; the endpoint singularity at b=1
is included by the Chebyshev change of variables. -/
theorem integral_kestenMcKayMeasure_eq_circleAverage (b : ℕ) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂kestenMcKayMeasure b =
      circleAverage (fun z : ℂ => f (treeRadius b*z.re) * kestenAngularWeight b z.re) 0 1 := by
  let R := treeRadius b
  let g := fun y : ℝ => f (R*y)*kestenAngularWeight b y
  have hg : ContinuousOn g (Icc (-1) 1) :=
    (hf.comp (continuous_const.mul continuous_id)).continuousOn.mul (kestenAngularWeight_continuousOn b hb)
  rw [circleAverage_realPart g hg, ← Polynomial.Chebyshev.integral_measureT_eq_integral_cos,
    Polynomial.Chebyshev.integral_measureT,integral_kestenMcKayMeasure]
  have hres := intervalIntegral.smul_integral_comp_mul_left (a := (-1:ℝ)) (b:= (1:ℝ))
    (fun x => kestenMcKayDensity b x*f x) R
  simp only [mul_neg_one,mul_one, smul_eq_mul] at hres
  rw [← hres, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  have h := rescaled_density b hb y
  dsimp only [g,R]
  rw [Real.sqrt_inv]
  linear_combination f (treeRadius b*y)*h

end IntervalsTuran.LPS1988
