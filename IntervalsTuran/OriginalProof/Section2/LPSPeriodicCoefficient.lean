module
public import IntervalsTuran.OriginalProof.Section2.PeriodicDivisorLemma

/-! The corrected periodic divisor lemma, also including constant functions
with period one. -/
@[expose] public section
open Filter Function
open scoped Topology
namespace IntervalsTuran.LPS1988

theorem periodic_divisor_coefficient_coprime {p m : ℕ} (hp : p.Prime)
    (hcop : p.Coprime m) {G : ℕ → ℂ} (hG : Periodic G m)
    (hlim : Tendsto (fun k : ℕ => divisorCoefficient G (p ^ k) / (p : ℂ) ^ k)
      atTop (𝓝 0)) (k : ℕ) : divisorCoefficient G (p ^ k) = 0 := by
  by_cases hm : 1 < m
  · exact periodic_divisor_coefficient_vanishes hp hm hcop hG hlim k
  have hmpos : m ≠ 0 := by
    rintro rfl
    have h := hp.one_lt
    simp_all
  have hmone : m = 1 := by omega
  subst m
  apply periodic_divisor_coefficient_vanishes (m:=p+1) hp (by have := hp.pos; omega)
    (by simp) _ hlim k
  intro j
  have hh := hG.nat_mul (p+1) j
  change G (j + (p+1)*1) = G j at hh
  simpa using hh

end IntervalsTuran.LPS1988
