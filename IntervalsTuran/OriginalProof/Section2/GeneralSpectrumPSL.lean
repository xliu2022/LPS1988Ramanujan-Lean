module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumRepresentation
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumTrace

@[expose] public section
noncomputable section
open scoped BigOperators MatrixGroups UpperHalfPlane ModularForm
namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS
open QEC.Coding.TannerLiftedProduct

/-- The full real zero-sum adjacency bound, uniformly in the generating prime. -/
theorem cayley_zeroSumBound_of_representation {p : ℕ} (a : LPSResiduePrime p)
    (hrep : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |((PowerSeries.coeff (p^n) (lpsTraceThetaSeries a.q) : ℕ) : ℝ) -
        representationMainTerm p a.q n| ≤ C * (((n+1 : ℕ) : ℝ) * (Real.sqrt p)^n)) :
    (cayley a).HasZeroSumBound (2*Real.sqrt p) := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  have hp : (0:ℝ)<p := by exact_mod_cast a.degreePrime.pos
  obtain ⟨C,hC,hb⟩ := hrep
  have horder : ((cayley a).order : ℝ) = (a.q : ℝ)*((a.q:ℝ)^2-1)/2 := by
    rw [cayley_order, ← Spectral.pslOrder_eq_standard]
    exact Spectral.pslOrder_cast a.q
  have hq1 : (1:ℝ) < a.q := by exact_mod_cast a.prime.one_lt
  have hden : (a.q:ℝ)*((a.q:ℝ)^2-1) ≠ 0 := mul_ne_zero (by positivity) (by nlinarith)
  apply (cayley a).hasZeroSumBound_of_heckeTraceGrowth hp
  apply (cayley a).heckeTraceGrowth_of_coefficient_bound hp.le
    (((cayley a).order : ℝ)/2*C) (by positivity)
  intro n
  have hs : IsSquare ((p^(2*n) : ℕ) : ZMod a.q) := by
    refine ⟨(p : ZMod a.q)^n, ?_⟩
    rw [Nat.cast_pow, two_mul, pow_add]
  have he := hb (2*n)
  rw [representationMainTerm, if_pos hs, pow_mul (Real.sqrt (p:ℝ)), Real.sq_sqrt hp.le] at he
  rw [zeroSumHeckeTrace_eq_theta]
  calc
    _ = ((cayley a).order : ℝ)/2 *
        |((PowerSeries.coeff (p^(2*n)) (lpsTraceThetaSeries a.q) : ℕ) : ℝ) -
          4*(∑ i ∈ Finset.range (2*n+1), (p:ℝ)^i)/((a.q:ℝ)*((a.q:ℝ)^2-1))| := by
      have hm (k x y : ℝ) (hk : 0 ≤ k) : k * |x-y| = |k*(x-y)| := by
        rw [abs_mul, abs_of_nonneg hk]
      rw [hm _ _ _ (by positivity)]
      congr 1
      have algebra (d x y : ℝ) (hd : d ≠ 0) :
          d/2/2*x-y = d/2/2*(x-4*y/d) := by field_simp; ring
      rw [horder]
      exact algebra _ _ _ hden
    _ ≤ ((cayley a).order : ℝ)/2 * (C * (((2*n+1 : ℕ) : ℝ)*(p:ℝ)^n)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem cayley_generates_of_spectral {p : ℕ} (a : LPSResiduePrime p)
    (hb : (cayley a).HasZeroSumBound (2*Real.sqrt p)) :
    Subgroup.closure ((cayley a).generators : Set (cayley a).Vertex) = ⊤ := by
  apply (cayley a).closure_generators_eq_top_of_zeroSum hb
  rw [cayley_valency, Nat.cast_add, Nat.cast_one]
  have hp : (1:ℝ)<p := by exact_mod_cast a.degreePrime.one_lt
  have hroot : 1 < Real.sqrt (p:ℝ) := by nlinarith [Real.sq_sqrt (le_trans zero_le_one hp.le), Real.sqrt_nonneg (p:ℝ)]
  nlinarith [Real.sq_sqrt (le_trans zero_le_one hp.le), sq_pos_of_pos (sub_pos.mpr hroot)]

end IntervalsTuran.OriginalProof.Section2.GeneralLPS
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralLPS.cayley_zeroSumBound_of_representation
