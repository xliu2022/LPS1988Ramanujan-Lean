module
public import IntervalsTuran.OriginalProof.Section2.KestenMcKayLimit
public import IntervalsTuran.OriginalProof.Section2.LPSInfiniteFamilies

/-! The limiting law specialized to both actual families as the modulus tends to infinity. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology MatrixGroups Classical
namespace IntervalsTuran.LPS1988

private theorem limit_of_eventually_regular {V : ℕ → Type*} [∀ j, Fintype (V j)]
    [∀ j, Nonempty (V j)] [∀ j, DecidableEq (V j)] (G : (j : ℕ) → SimpleGraph (V j))
    [∀ j, DecidableRel (G j).Adj] {b : ℕ} (hb : 0 < b)
    (hreg : ∀ᶠ j in atTop, (G j).IsRegularOfDegree (b+1))
    (hg : ∀ n : ℕ, ∀ᶠ j in atTop, ∀ (a : V j) (c : (G j).Walk a a), c.IsCycle → n < c.length)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun j => spectralAverage G j f) atTop (𝓝 (∫ x, f x ∂kestenMcKayMeasure b)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hreg
  apply (tendsto_add_atTop_iff_nat k).mp
  rw [integral_kestenMcKayMeasure b f]
  exact kesten_mckay_weak_limit (V := fun n => V (n+k)) (fun n => G (n+k)) hb
    (fun n => hk (n+k) (by omega))
    (fun n => (tendsto_add_atTop_nat k).eventually (hg n)) f hf

open OriginalProof.Section2

/-- Empirical spectral law on the actual PSL graphs, for arbitrary sequences q → ∞. -/
theorem psl_family_density {p : ℕ} (a : ℕ → GeneralPSLAll.Parameters p)
    (hq : Tendsto (fun j => (a j).q) atTop atTop) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun j => spectralAverage (fun j => GeneralPSLAll.simpleGraph (a j)) j f)
      atTop (𝓝 (∫ x, f x ∂kestenMcKayMeasure p)) := by
  apply limit_of_eventually_regular _ (a 0).degreePrime.pos _ _ f hf
  · filter_upwards [hq.eventually_ge_atTop (2*p+1)] with j hj
    apply GeneralPSLAll.simpleGraph_isRegular
    have h := Nat.le_self_pow (by decide : 2≠0) (a j).q
    omega
  · intro n
    filter_upwards [hq.eventually_ge_atTop (p^n+1)] with j hj
    intro v c hc
    have he := GeneralPSLAll.cycle_length_bound (a j) c hc
    have h := Nat.le_self_pow (by decide : 2≠0) (a j).q
    by_contra! hlen
    have hh := Nat.pow_le_pow_right (a j).degreePrime.pos hlen
    omega

/-- Empirical spectral law on the actual PGL graphs, with both trivial eigenvalues
included in the finite-sample average. -/
theorem pgl_family_density {p : ℕ} (a : ℕ → GeneralPGL.Parameters p)
    (hq : Tendsto (fun j => (a j).q) atTop atTop) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun j => spectralAverage (fun j => GeneralPGL.simpleGraph (a j)) j f)
      atTop (𝓝 (∫ x, f x ∂kestenMcKayMeasure p)) := by
  apply limit_of_eventually_regular _ (a 0).degreePrime.pos _ _ f hf
  · filter_upwards [hq.eventually_ge_atTop (2*p+1)] with j hj
    apply GeneralPGL.simpleGraph_isRegular
    have h := Nat.le_self_pow (by decide : 2≠0) (a j).q
    omega
  · intro n
    filter_upwards [hq.eventually_ge_atTop (4*p^n+1)] with j hj
    intro v c hc
    have he := GeneralPGL.cycle_length_bound (a j) c hc
    have h := Nat.le_self_pow (by decide : 4≠0) (a j).q
    by_contra! hlen
    have hh := Nat.pow_le_pow_right (a j).degreePrime.pos hlen
    omega

end IntervalsTuran.LPS1988
