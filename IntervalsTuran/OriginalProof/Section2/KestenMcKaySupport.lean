/- The support of the explicit measure in Proposition 4.3. -/
module
public import IntervalsTuran.OriginalProof.Section2.KestenMcKayDensity
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace IntervalsTuran.LPS1988

theorem kestenMcKayDensity_pos (b : ℕ) {x : ℝ} (hx : x ∈ Ioo (-treeRadius b) (treeRadius b)) :
    0 < kestenMcKayDensity b x := by
  have h₁ : 0 < treeRadius b+x := by linarith [hx.1]
  have hr : 0 < 4*(b:ℝ)-x^2 := by nlinarith [mul_pos h₁ (sub_pos.mpr hx.2),treeRadius_sq b]
  have hd : 0 < ((b:ℝ)+1)^2-x^2 := by nlinarith [sq_nonneg ((b:ℝ)-1)]
  unfold kestenMcKayDensity
  positivity

/-- Every interior subinterval has positive mass and the spectrum fills the
closed tree interval, including the arcsine case b=1. -/
theorem kestenMcKay_support (b : ℕ) (hb : 0<b) :
    (kestenMcKayMeasure b).support = Icc (-treeRadius b) (treeRadius b) := by
  let I := Ioo (-treeRadius b) (treeRadius b)
  let μ := (volume : Measure ℝ).restrict I
  have hrestrict : μ = (volume : Measure ℝ).restrict (Ioc (-treeRadius b) (treeRadius b)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hac : μ ≪ kestenMcKayMeasure b := by
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro s hs
    rw [kestenMcKayMeasure, ← hrestrict] at hs
    have hm : Measurable (fun x => ENNReal.ofReal (kestenMcKayDensity b x)) :=
      ENNReal.measurable_ofReal.comp (kestenMcKayDensity_measurable b)
    have he := (ae_withDensity_iff (μ:=μ) (p:=fun x => x∈s) hm).mp hs
    filter_upwards [he,ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo
      (a := -treeRadius b) (b := treeRadius b))] with x h hx
    exact h (ENNReal.ofReal_pos.mpr (kestenMcKayDensity_pos b hx)).ne'
  apply Set.Subset.antisymm (Measure.support_subset_of_isClosed isClosed_Icc (kestenMcKayMeasure_ae_mem b))
  have hr : 0 < treeRadius b := by unfold treeRadius; positivity
  rw [← closure_Ioo (by linarith : -(treeRadius b) ≠ treeRadius b)]
  apply closure_minimal _ Measure.isClosed_support
  intro x hx
  apply hac.support_mono
  apply Measure.interior_inter_support
  exact ⟨by simpa [I,isOpen_Ioo.interior_eq] using hx,by simp [Measure.support_eq_univ]⟩

end IntervalsTuran.LPS1988
