/-
The periodic divisor-sum argument of Lubotzky–Phillips–Sarnak,
Ramanujan graphs (1988), Lemma 4.4, pp. 272–273.
-/
module

public import Mathlib.Data.Nat.Periodic
public import Mathlib.NumberTheory.PowModTotient
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

open Filter Function Finset
open scoped Topology

namespace IntervalsTuran.LPS1988

/-- The coefficient printed on the left of equation (4.17). -/
noncomputable def divisorCoefficient (G : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, (d : ℂ) * G d

private theorem periodic_tendsto_zero {f : ℕ → ℂ} {T : ℕ}
    (hT : 0 < T) (hf : Periodic f T) (hlim : Tendsto f atTop (𝓝 0)) (k : ℕ) :
    f k = 0 := by
  have hseq : Tendsto (fun j : ℕ => k + j * T) atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => j) _ tendsto_id
    intro j
    exact le_trans (Nat.le_mul_of_pos_right j hT) (Nat.le_add_left _ _)
  have hconst : Tendsto (fun _ : ℕ => f k) atTop (𝓝 0) := by
    exact (hlim.comp hseq).congr (fun j => hf.nat_mul j k)
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- In the application the period is 4q². Coprimality with p guarantees
that every initial value on the orbit of the powers of p recurs. -/
theorem periodic_divisor_coefficient_vanishes {p m : ℕ} (hp : p.Prime)
    (hm : 1 < m) (hcop : p.Coprime m) {G : ℕ → ℂ} (hG : Periodic G m)
    (hlim : Tendsto (fun k : ℕ => divisorCoefficient G (p ^ k) / (p : ℂ) ^ k)
      atTop (𝓝 0)) (k : ℕ) : divisorCoefficient G (p ^ k) = 0 := by
  let A (j : ℕ) := divisorCoefficient G (p ^ j)
  have hrec (j : ℕ) : A (j + 1) = A j + (p : ℂ) ^ (j+1) * G (p ^ (j+1)) := by
    simp only [A, divisorCoefficient, Nat.sum_divisors_prime_pow hp, Nat.cast_pow]
    exact Finset.sum_range_succ _ _
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsucc : Tendsto (fun j : ℕ => A (j+1) / (p : ℂ) ^ (j+1)) atTop (𝓝 0) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hdif : Tendsto (fun j : ℕ => A (j+1) / (p : ℂ) ^ (j+1)
        - (A j / (p : ℂ) ^ j) / p) atTop (𝓝 0) := by
    simpa using hsucc.sub (hlim.div_const (p : ℂ))
  have hvalues : Tendsto (fun j : ℕ => G (p ^ j)) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    refine hdif.congr (fun j => ?_)
    rw [hrec, pow_succ]
    field_simp
    ring
  have hperiod : Periodic (fun j : ℕ => G (p ^ j)) m.totient := by
    intro j
    dsimp
    rw [← hG.map_mod_nat (p ^ (j + m.totient)), ← hG.map_mod_nat (p ^ j),
      Nat.pow_add_totient_mod_eq hm hcop]
  have hz (j : ℕ) : G (p ^ j) = 0 :=
    periodic_tendsto_zero (Nat.totient_pos.mpr (by omega)) hperiod hvalues j
  simp [divisorCoefficient, Nat.sum_divisors_prime_pow hp, hz]

/-- The corrected lemma with exactly the period occurring in (4.16). -/
theorem periodic_divisor_coefficient_lps {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpodd : Odd p) (hpq : p ≠ q) {G : ℕ → ℂ}
    (hG : Periodic G (4*q^2))
    (hlim : Tendsto (fun k : ℕ => divisorCoefficient G (p ^ k) / (p : ℂ) ^ k)
      atTop (𝓝 0)) (k : ℕ) : divisorCoefficient G (p ^ k) = 0 := by
  have h2 : p.Coprime 2 := hpodd.coprime_two_right
  have h4 : p.Coprime 4 := by simpa using h2.pow_right 2
  exact periodic_divisor_coefficient_vanishes hp (by have := hq.two_le; nlinarith)
    (h4.mul_right ((Nat.coprime_primes hp hq).mpr hpq |>.pow_right 2)) hG hlim k

/-- Period five, one off the multiples of five and zero on those multiples. -/
def periodFiveExample (n : ℕ) : ℂ := if n % 5 = 0 then 0 else 1

theorem periodFiveExample_periodic : Periodic periodFiveExample 5 := by
  intro n
  simp [periodFiveExample]

theorem periodFiveExample_coefficient (k : ℕ) :
    divisorCoefficient periodFiveExample (5 ^ k) = 1 := by
  induction k with
  | zero => norm_num [divisorCoefficient, periodFiveExample]
  | succ k h =>
    rw [divisorCoefficient, Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
      Finset.sum_range_succ]
    rw [divisorCoefficient, Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)] at h
    rw [h]
    have hz : periodFiveExample (5 ^ (k+1)) = 0 := by simp [periodFiveExample, pow_succ]
    simp [hz]

theorem periodFiveExample_normalized_tends_to_zero :
    Tendsto (fun k : ℕ => divisorCoefficient periodFiveExample (5 ^ k) / (5 : ℂ)^k)
      atTop (𝓝 0) := by
  simp_rw [periodFiveExample_coefficient, one_div, ← inv_pow]
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  norm_num

end IntervalsTuran.LPS1988
