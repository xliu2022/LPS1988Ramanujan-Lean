module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumGap

/-! The literal epsilon-exponent version of formula (1.5). -/
@[expose] public section
noncomputable section
open scoped Asymptotics
namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS
open QEC.Coding.TannerLiftedProduct
open Filter Asymptotics

/-- The representation number is the number of integral solutions of
x₀²+(2q)²(x₁²+x₂²+x₃²)=pᵏ, written here as the cardinality of its finite shell. -/
theorem representation_asymptotic_of_sharp_bound (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hb : LabelledHecke.RepresentationEstimate p q) (ε : ℝ) (hε : 0 < ε) :
    (fun k : ℕ => ((lpsTraceQuadraticShell q (p^k)).card : ℝ) -
      representationMainTerm p q k) =O[atTop]
    (fun k : ℕ => (p:ℝ)^((1/2+ε)*(k:ℝ))) := by
  obtain ⟨C,hC,hb⟩ := hb
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : (0:ℝ) < p := by linarith
  let r := (p:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow hp hε
  apply IsBigO.of_bound (C * (r/(r-1)))
  apply Filter.Eventually.of_forall
  intro k
  have hpol : ((k+1:ℕ):ℝ) ≤ r/(r-1)*r^k := by
    calc
      _ ≤ r^(k+1)/(r-1) := Nat.cast_le_pow_div_sub hr (k+1)
      _ = _ := by rw [pow_succ]; ring
  have hpow : (p:ℝ)^((1/2+ε)*(k:ℝ)) = (Real.sqrt (p:ℝ))^k*r^k := by
    rw [Real.rpow_mul_natCast hpos.le, Real.rpow_add hpos, ← Real.sqrt_eq_rpow, mul_pow]
  have hk := hb k
  rw [coeff_lpsTraceThetaSeries] at hk
  simp only [Real.norm_eq_abs, hpow, abs_of_nonneg (by positivity :
    0 ≤ (Real.sqrt (p:ℝ))^k*r^k)]
  calc
    _ ≤ C * (((k+1:ℕ):ℝ)*(Real.sqrt (p:ℝ))^k) := hk
    _ ≤ C * ((r/(r-1)*r^k)*(Real.sqrt (p:ℝ))^k) := by gcongr
    _ = _ := by ring

end IntervalsTuran.OriginalProof.Section2.GeneralLPS
