module

public import IntervalsTuran.OriginalProof.Section2.LPSCuspHeckeBound
public import IntervalsTuran.OriginalProof.Section2.LPSLocalSpectral

/-! Prime-power coefficients of the four-variable theta series of LPS (1.3). -/

@[expose] public section
noncomputable section
open scoped BigOperators MatrixGroups UpperHalfPlane ModularForm

namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS
open QEC.Coding.TannerLiftedProduct

private theorem chebyshevU_bound (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) :
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ ((n+1 : ℕ) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [abs_mul] using (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
  | more n h₀ _ =>
    rw [show ((n+2 : ℕ) : ℤ) = (n : ℤ)+2 by omega,
      Polynomial.Chebyshev.U_eq_two_mul_T_add_U]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    have hT := Polynomial.Chebyshev.abs_eval_T_real_le_one ((n : ℤ)+2) hx
    calc
      _ ≤ |2 * (Polynomial.Chebyshev.T ℝ ((n : ℤ)+2)).eval x| +
          |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| := abs_add_le _ _
      _ ≤ 2 + ((n+1 : ℕ) : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        linarith
      _ = _ := by push_cast; ring

private theorem norm_hecke_evaluation_le {p : ℝ} (hp : 0 < p) (x : ℝ)
    (hx : |x| ≤ 2 * Real.sqrt p) (n : ℕ) :
    ‖(lpsHeckePolynomial ℂ (p : ℂ) n).eval (x : ℂ)‖ ≤
      ((n+1 : ℕ) : ℝ) * (Real.sqrt p)^n := by
  rw [Hecke.complex_eval_ofReal, Complex.norm_real, Real.norm_eq_abs]
  let r := Real.sqrt p
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hnorm : |x / (2*r)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*r)]
    apply (div_le_iff₀ (by positivity : 0<2*r)).mpr
    simpa [r] using hx
  have hrewrite : 2*r*(x/(2*r)) = x := by field_simp
  rw [← hrewrite, lpsHeckePolynomial_eval_two_mul_sqrt_mul hp.le, abs_mul,
    abs_of_nonneg (pow_nonneg hr.le n), mul_comm (((n+1:ℕ):ℝ))]
  exact mul_le_mul_of_nonneg_left (chebyshevU_bound _ hnorm n) (pow_nonneg hr.le _)

/-- The sharp prime-power coefficient estimate, including odd powers. -/
theorem cusp_prime_power_bound (M p : ℕ) [NeZero M] [Fact p.Prime] (hcop : p.Coprime M)
    (hHecke : LPS.CuspHeckeEigenvalueBound M p hcop)
    (f : CuspForm (CongruenceSubgroup.Gamma0 M : Subgroup (GL (Fin 2) ℝ)) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖PowerSeries.coeff (p^n) (UpperHalfPlane.qExpansion 1 f)‖ ≤
        C * (((n+1 : ℕ) : ℝ) * (Real.sqrt p)^n) := by
  classical
  obtain ⟨b, lambda, hb, hexp⟩ := lpsCuspHecke_exists_realCoefficientExpansion M p hcop
  let c := fun i => PowerSeries.coeff 1 (UpperHalfPlane.qExpansion 1 (b i))
  refine ⟨∑ i, ‖b.repr f i‖ * ‖c i‖, Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  intro n
  rw [hexp]
  let B := ((n+1 : ℕ) : ℝ) * (Real.sqrt p)^n
  calc
    _ ≤ ∑ i, ‖b.repr f i * (lpsHeckePolynomial ℂ (p : ℂ) n).eval (lambda i : ℂ) * c i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, (‖b.repr f i‖ * ‖c i‖) * B := by
      apply Finset.sum_le_sum
      intro i _
      have he := norm_hecke_evaluation_le (by exact_mod_cast (Fact.out : p.Prime).pos)
        (lambda i) (hHecke _ (b i) (b.ne_zero i) (hb i)) n
      rw [norm_mul, norm_mul]
      calc
        _ ≤ (‖b.repr f i‖ * B) * ‖c i‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := (Finset.sum_mul ..).symm

theorem theta_even_cusp (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : Odd p) (hpq : p ≠ q) (hq4 : q%4=1) (n : ℕ) :
    PowerSeries.coeff (p^(2*n)) (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4)) =
      ((PowerSeries.coeff (p^(2*n)) (lpsTraceThetaSeries q) : ℕ) : ℂ) -
        4 * (∑ i ∈ Finset.range (2*n+1), (p:ℂ)^i) / ((q:ℂ)*((q:ℂ)^2-1)) := by
  have hn : ¬ q ∣ p := ((Fact.out : q.Prime).coprime_iff_not_dvd).mp
    ((Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr hpq.symm)
  rw [coeff_qExpansion_lpsThetaCuspidalRemainder_even_power p q hq4 hp hn,
    ArithmeticFunction.sigma_one_apply_prime_pow (Fact.out : p.Prime)]
  simp only [Nat.cast_sum, Nat.cast_pow]

/-- A represented value of the return form must be a square modulo q. -/
theorem theta_coeff_eq_zero_of_nonsquare (q m : ℕ) [Fact q.Prime]
    (h : ¬ IsSquare (m : ZMod q)) : PowerSeries.coeff m (lpsTraceThetaSeries q) = 0 := by
  rw [coeff_lpsTraceThetaSeries, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have e := (mem_lpsTraceQuadraticShell_iff (Fact.out : q.Prime).pos t).mp ht
  have hz := congrArg (Int.castRingHom (ZMod q)) e
  simp [lpsTraceQuadraticForm] at hz
  exact h ⟨(t.a : ZMod q), by simpa [sq] using hz.symm⟩

theorem theta_cusp_of_square (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp4 : p%4=1) (hq4 : q%4=1) (hpq : p ≠ q) (n : ℕ)
    (hs : IsSquare ((p^n : ℕ) : ZMod q)) :
    PowerSeries.coeff (p^n) (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4)) =
      ((PowerSeries.coeff (p^n) (lpsTraceThetaSeries q) : ℕ) : ℂ) -
        4 * (∑ i ∈ Finset.range (n+1), (p:ℂ)^i) / ((q:ℂ)*((q:ℂ)^2-1)) := by
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  have hqn : ¬ q ∣ p^n := fun hd =>
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mp
      ((Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr hpq.symm))
      ((Fact.out : q.Prime).dvd_of_dvd_pow hd)
  have hfour : ((p : ℕ) : ZMod 4) = 1 := by
    exact (ZMod.natCast_eq_natCast_iff p 1 4).mpr (show p ≡ 1 [MOD 4] from hp4)
  have hchi4 : lpsChi4E2Character ((p^n : ℕ) : ZMod 4) = 1 := by simp [hfour]
  have hchiq : lpsQuadraticE2Character q ((p^n : ℕ) : ZMod q) = 1 := by
    obtain ⟨r, hr⟩ := hs
    have hr0 : r ≠ 0 := by
      intro hz
      have hz' : ((p^n : ℕ) : ZMod q) = 0 := by simp [hr, hz]
      exact hqn ((ZMod.natCast_eq_zero_iff _ _).mp hz')
    rw [hr, ← sq]
    exact lpsQuadraticE2Character_square q r hr0
  rw [coeff_qExpansion_lpsThetaCuspidalRemainder,
    lpsThetaEisensteinCorrectionCoefficient_of_unit_characters q _
      hp.pow.not_two_dvd_nat hqn hchi4 hchiq,
    ArithmeticFunction.sigma_one_apply_prime_pow (Fact.out : p.Prime)]
  simp only [Nat.cast_sum, Nat.cast_pow]

/-- The normalized main term in LPS (1.5), expressed uniformly in the two residue cases. -/
def representationMainTerm (p q n : ℕ) [Fact q.Prime] : ℝ := by
  classical
  exact if IsSquare ((p^n : ℕ) : ZMod q)
    then 4 * (∑ i ∈ Finset.range (n+1), (p:ℝ)^i) / ((q:ℝ)*((q:ℝ)^2-1))
    else 0

end IntervalsTuran.OriginalProof.Section2.GeneralLPS
