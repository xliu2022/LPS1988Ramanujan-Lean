module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumDiameterArithmetic
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaperGroups
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLTestVectors

/-! The exact lower bound on the diameter in the square branch on p. 275.
The two projective directions give a fourth-power lower bound, which
implies the stated logarithmic lower bound; q=5 follows from the order
and the elementary ball-counting bound. -/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
variable {p : ℕ}

/-- Lifts of the two projective directions have incompatible square roots
modulo q² unless at least one has norm at least q⁴/16. -/
theorem diameter_fourth_power (a : Parameters p) :
    a.q^4 ≤ 16*p^(simpleGraph a).diam := by
  obtain ⟨wi,wh,hi,hh,hia,hic,hid,hhb,hhc,hhd⟩ :=
    exists_diameter_test_words a (simpleGraph_connected a)
  exact fourth_power_of_two_words a wi wh hi hh hia hic hid hhb hhc hhd

/-- The exact integer form of the lower bound on the diameter in the
nonbipartite branch, for every admissible pair (p,q). -/
theorem order_le_pow_diameter (a : Parameters p) :
    (cayley a).order ≤ p^(simpleGraph a).diam := by
  have hf := diameter_fourth_power a
  have hm := moore_diameter_bound a
  rw [cayley_order] at hm ⊢
  set D := (simpleGraph a).diam
  by_cases hq : 8 ≤ a.q
  · have horder : 16*(a.q*(a.q^2-1)/2) ≤ a.q^4 := by
      have hhalf := Nat.div_mul_le_self (a.q*(a.q^2-1)) 2
      have hsub : a.q^2-1 ≤ a.q^2 := Nat.sub_le _ _
      nlinarith only [hhalf, Nat.mul_le_mul_left a.q hsub,
        Nat.mul_le_mul_right (a.q^3) hq]
    omega
  have hq5 : a.q=5 := by have := a.prime.two_le; have := a.modFour; omega
  rw [hq5] at hf hm ⊢
  norm_num at hf hm ⊢
  have hpne : p ≠ 5 := by
    intro h
    have e : p=a.q := h.trans hq5.symm
    exact a.degree_nonzero ((congrArg (fun n : ℕ => (n : ZMod a.q)) e).trans (ZMod.natCast_self _))
  have hp9 : 9 ≤ p := by have := a.degreePrime.two_le; have := a.degreeModFour; omega
  by_cases hD : 2 ≤ D
  · have hpow := Nat.pow_le_pow_right a.degreePrime.pos hD
    have h2 : 60 ≤ p^2 := by nlinarith [Nat.mul_le_mul hp9 hp9]
    exact h2.trans hpow
  have hD1 : D=1 := by
    rcases Nat.eq_zero_or_pos D with h | h
    · simp [h] at hf
    · omega
  rw [hD1,pow_one] at hm ⊢
  have hp' : p-1+1=p := by omega
  have hid : (p+1)*p = (p-1)*(p+2)+2 := by
    calc
      _ = ((p-1+1)+1)*(p-1+1) := by rw [hp']
      _ = (p-1)*((p-1+1)+2)+2 := by ring
      _ = _ := by rw [hp']
  rw [hid] at hm
  have h := Nat.le_of_mul_le_mul_left (by omega : (p-1)*60 ≤ (p-1)*(p+2)) (by omega : 0<p-1)
  have := a.degreeModFour
  omega

/-- LPS (p. 275), square-determinant branch. -/
theorem log_order_le_diameter (a : Parameters p) :
    Real.log ((cayley a).order : ℝ)/Real.log (p:ℝ) ≤ ((simpleGraph a).diam:ℝ) := by
  have hz : 0 < (cayley a).order := Fintype.card_pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast a.degreePrime.one_lt
  have hr : ((cayley a).order : ℝ) ≤ (p:ℝ)^(simpleGraph a).diam := by
    exact_mod_cast order_le_pow_diameter a
  apply (div_le_iff₀ (Real.log_pos hp1)).mpr
  simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hz) hr

#print axioms diameter_fourth_power
#print axioms order_le_pow_diameter
#print axioms log_order_le_diameter
end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
