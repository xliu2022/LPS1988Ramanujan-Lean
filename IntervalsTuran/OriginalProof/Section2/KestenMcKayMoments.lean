/- Identifying all the moments of the explicit LPS density with tree walks. -/
module
public import IntervalsTuran.OriginalProof.Section2.KestenMcKayDensity
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumTreeKernel

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace IntervalsTuran.LPS1988

/-- Each moment of the explicit Kesten–McKay density is exactly the number
of closed walks from a fixed vertex of the infinite (b+1)-regular tree. -/
theorem kestenMcKay_moment (b : ℕ) (hb : 0 < b) (n : ℕ) :
    ∫ x, x^n ∂kestenMcKayMeasure b = treeEntry b n 0 := by
  rw [integral_kestenMcKayMeasure_eq_circleAverage _ hb (fun x : ℝ => x^n) (by fun_prop),
    ← kestenKernel_moment b hb n 0]
  apply circleAverage_congr_sphere
  intro z hz
  have hz' : ‖z‖=1 := by simpa using hz
  simp [kestenKernel_zero_re b hb z hz', treeRadius, treeSpectralCoordinate, kestenAngularWeight]

theorem kestenMcKay_isProbabilityMeasure (b : ℕ) (hb : 0 < b) :
    IsProbabilityMeasure (kestenMcKayMeasure b) := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [treeEntry, Measure.real, integral_const] using kestenMcKay_moment b hb 0

theorem kestenMcKay_continuous_integrable (b : ℕ) (hb : 0 < b) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f (kestenMcKayMeasure b) := by
  let := kestenMcKay_isProbabilityMeasure b hb
  have hi := hf.continuousOn.integrableOn_compact (μ := kestenMcKayMeasure b)
    (isCompact_Icc (a := -(treeRadius b)) (b := treeRadius b))
  simpa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (kestenMcKayMeasure_ae_mem b)] using hi

end IntervalsTuran.LPS1988
