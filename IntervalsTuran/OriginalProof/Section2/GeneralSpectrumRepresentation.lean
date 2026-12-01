module

public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumArithmetic

/-! The arithmetic estimate (1.5) at all prime powers, and the Ramanujan
theorem for all admissible degree primes in the existing residue-branch graphs. -/

@[expose] public section
noncomputable section
open scoped BigOperators MatrixGroups UpperHalfPlane ModularForm

namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS
open QEC.Coding.TannerLiftedProduct

local instance (q : ℕ) [Fact q.Prime] : NeZero ((4*q)^2) := ⟨LPS.localCuspLevel_ne_zero q⟩

theorem thetaLevelCoprime (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hpq : p ≠ q) : p.Coprime ((4*q)^2) := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have h4 : p.Coprime 4 := by simpa using ho.coprime_two_right.pow_right 2
  exact (h4.mul_right ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq)).pow_right 2

/-- LPS (1.5) with a polynomial factor k+1 in place of an arbitrary
exponential loss. Includes both parities and both residue cases. -/
theorem representation_deviation_bound_of_hecke (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp4 : p%4=1) (hq4 : q%4=1) (hpq : p ≠ q) :
    LPS.CuspHeckeEigenvalueBound ((4*q)^2) p (thetaLevelCoprime p q hp4 hpq) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |((PowerSeries.coeff (p^n) (lpsTraceThetaSeries q) : ℕ) : ℝ) -
        representationMainTerm p q n| ≤ C * (((n+1 : ℕ) : ℝ) * (Real.sqrt p)^n) := by
  classical
  letI : NeZero ((4*q)^2) := ⟨LPS.localCuspLevel_ne_zero q⟩
  have hcop := thetaLevelCoprime p q hp4 hpq
  intro hHecke
  obtain ⟨C, hC, hb⟩ := cusp_prime_power_bound _ p hcop hHecke (lpsThetaCuspidalRemainder q hq4)
  refine ⟨C,hC,?_⟩
  intro n
  by_cases hs : IsSquare ((p^n : ℕ) : ZMod q)
  · have he := hb n
    rw [theta_cusp_of_square p q hp4 hq4 hpq n hs] at he
    simp only [representationMainTerm, if_pos hs]
    have e : (((PowerSeries.coeff (p^n) (lpsTraceThetaSeries q) : ℕ) : ℂ) -
        4*(∑ i ∈ Finset.range (n+1), (p:ℂ)^i)/((q:ℂ)*((q:ℂ)^2-1))) =
        Complex.ofReal (((PowerSeries.coeff (p^n) (lpsTraceThetaSeries q) : ℕ) : ℝ) -
        4*(∑ i ∈ Finset.range (n+1), (p:ℝ)^i)/((q:ℝ)*((q:ℝ)^2-1))) := by push_cast; rfl
    simpa only [e, Complex.norm_real, Real.norm_eq_abs] using he
  · rw [theta_coeff_eq_zero_of_nonsquare q _ hs]
    simp only [representationMainTerm, if_neg hs, Nat.cast_zero, sub_zero, abs_zero]
    positivity

end IntervalsTuran.OriginalProof.Section2.GeneralLPS
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralLPS.representation_deviation_bound_of_hecke
