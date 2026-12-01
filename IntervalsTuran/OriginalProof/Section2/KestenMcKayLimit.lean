module
public import IntervalsTuran.OriginalProof.Section2.HighGirthWeakLimit
public import IntervalsTuran.OriginalProof.Section2.KestenMcKayMoments

/-! Proposition 4.3 with the explicit Kesten–McKay density. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace IntervalsTuran.LPS1988

theorem kesten_mckay_weak_limit {V : ℕ → Type*} [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
    [∀ j, DecidableEq (V j)] (G : (j : ℕ) → SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] {b : ℕ} (hb : 0 < b)
    (hreg : ∀ j, (G j).IsRegularOfDegree (b+1))
    (hg : ∀ n : ℕ, ∀ᶠ j in atTop, ∀ (a : V j) (c : (G j).Walk a a), c.IsCycle → n < c.length)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun j => spectralAverage G j f) atTop
      (𝓝 (∫ x in -(treeRadius b)..treeRadius b, kestenMcKayDensity b x * f x)) := by
  rw [← integral_kestenMcKayMeasure b f]
  letI := kestenMcKay_isProbabilityMeasure b hb
  apply high_girth_weak_limit G hreg hg _ (kestenMcKay_moment b hb) f hf
  have hrad : treeRadius b ≤ (b:ℝ)+1 := by
    unfold treeRadius
    nlinarith [sq_nonneg (Real.sqrt (b:ℝ)-1), Real.sq_sqrt (show 0 ≤ (b:ℝ) by positivity)]
  filter_upwards [kestenMcKayMeasure_ae_mem b] with x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end IntervalsTuran.LPS1988
