module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! A finite second-moment sieve for simultaneous quadratic nonresidues.
Completing the mixed quadratic characters over a pair of distinct primes
gives a bound uniform in the length of the interval. -/
@[expose] public section
noncomputable section
open Finset
namespace IntervalsTuran.LPS1988

private theorem jacobi_product_le (p r n : ℕ) :
    jacobiSym (n : ℤ) p * jacobiSym (n : ℤ) r ≤ 1 := by
  rcases jacobiSym.trichotomy n p with h | h | h <;>
    rcases jacobiSym.trichotomy n r with h' | h' | h' <;> simp [h, h']

private theorem partial_period_le {L : ℕ} (hL : 0 < L) (f : ℕ → ℤ)
    (hperiod : ∀ n, f (L + n) = f n)
    (hzero : ∑ n ∈ range L, f n = 0) (hbound : ∀ n, f n ≤ 1) (N : ℕ) :
    ∑ n ∈ range N, f n ≤ (L : ℤ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hs : N < L
    · calc
        _ ≤ ∑ _n ∈ range N, (1 : ℤ) := sum_le_sum fun n _ => hbound n
        _ ≤ (L : ℤ) := by simp; omega
    · have hsplit : N = L + (N - L) := by omega
      calc
        _ = (∑ n ∈ range L, f n) + ∑ n ∈ range (N-L), f (L+n) := by
          conv_lhs => rw [hsplit, sum_range_add]
        _ = ∑ n ∈ range (N-L), f n := by simp [hzero, hperiod]
        _ ≤ (L : ℤ) := ih (N-L) (by omega)

private theorem sum_zmod_range {L : ℕ} [NeZero L] (F : ZMod L → ℤ) :
    (∑ n ∈ range L, F n) = ∑ z : ZMod L, F z := by
  rw [← Fin.sum_univ_eq_sum_range]
  convert (ZMod.finEquiv L).toEquiv.sum_comp F using 2 with i
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ L =>
    apply congrArg F
    exact ZMod.natCast_zmod_val (n := L+1) i

/-- Distinct odd primes have vanishing mixed character sum on a complete
period. A remaining incomplete period contributes at most its length. -/
theorem jacobi_mixed_sum_le {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (ho : p ≠ 2) (hne : p ≠ r) (N : ℕ) :
    ∑ n ∈ range N, jacobiSym (n : ℤ) p * jacobiSym (n : ℤ) r ≤ (p*r : ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hr).mpr hne)
  let f (z : ZMod p × ZMod r) := quadraticChar (ZMod p) z.1 * quadraticChar (ZMod r) z.2
  have hnat (n : ℕ) : f (e (n : ZMod (p*r))) = jacobiSym (n : ℤ) p * jacobiSym (n : ℤ) r := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p, ← jacobiSym.legendreSym.to_jacobiSym r]
    simp [f, legendreSym]
  have hper (n : ℕ) : f (e ((p*r+n : ℕ) : ZMod (p*r))) = f (e (n : ZMod (p*r))) := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add]
  have hz : ∑ n ∈ range (p*r), f (e (n : ZMod (p*r))) = 0 := by
    rw [sum_zmod_range (fun z => f (e z))]
    change ∑ z, f (e.toEquiv z) = 0
    rw [e.toEquiv.sum_comp f]
    simp only [f, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
    rw [quadraticChar_sum_zero (by simpa only [ZMod.ringChar_zmod_n] using ho), zero_mul]
  simpa only [hnat] using partial_period_le (Nat.mul_pos hp.pos hr.pos)
    (fun n => f (e (n : ZMod (p*r)))) hper hz
    (fun n => by simpa only [hnat] using jacobi_product_le p r n) N

/-- If every element of B is a quadratic nonresidue at each prime of S,
the second moment controls the cardinality of B. -/
theorem nonsquare_sieve (S B : Finset ℕ) (D N : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (ho : ∀ p ∈ S, p ≠ 2)
    (hmax : ∀ p ∈ S, p ≤ D) (hB : B ⊆ range N)
    (hbad : ∀ x ∈ B, ∀ p ∈ S, jacobiSym (x : ℤ) p = -1) :
    B.card * S.card^2 ≤ N*S.card + D^2*S.card^2 := by
  let f (p n : ℕ) := jacobiSym (n : ℤ) p
  have hbadSum (n : ℕ) (hn : n ∈ B) : (∑ p ∈ S, f p n) = -(S.card : ℤ) := by
    rw [sum_congr rfl fun p hpS => show f p n = -1 from hbad n hn p hpS]
    simp
  have hlow : (B.card : ℤ)*(S.card : ℤ)^2 ≤ ∑ n ∈ range N, (∑ p ∈ S, f p n)^2 := by
    calc
      _ = ∑ n ∈ B, (∑ p ∈ S, f p n)^2 := by
        rw [sum_congr rfl fun n hn => congrArg (fun x : ℤ => x^2) (hbadSum n hn)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hB fun n _ _ => sq_nonneg _
  have hpair (p : ℕ) (hpS : p ∈ S) (r : ℕ) (hrS : r ∈ S) :
      (∑ n ∈ range N, f p n * f r n) ≤ (if r = p then (N : ℤ) else 0) + (D : ℤ)^2 := by
    by_cases he : r = p
    · subst r
      simp only [ite_true]
      calc
        _ ≤ ∑ _n ∈ range N, (1 : ℤ) := sum_le_sum fun n _ => jacobi_product_le p p n
        _ ≤ _ := by simp
    · simp only [ite_eq_right he, zero_add]
      have hj := jacobi_mixed_sum_le (hp p hpS) (hp r hrS) (ho p hpS) (Ne.symm he) N
      exact hj.trans (by exact_mod_cast (show p*r ≤ D^2 by rw [pow_two]; exact Nat.mul_le_mul (hmax _ hpS) (hmax _ hrS)))
  have hhi : ∑ n ∈ range N, (∑ p ∈ S, f p n)^2 ≤ (N : ℤ)*S.card + (D : ℤ)^2*(S.card : ℤ)^2 := by
    calc
      _ = ∑ p ∈ S, ∑ r ∈ S, ∑ n ∈ range N, f p n * f r n := by
        simp only [pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro p hpS
        rw [sum_comm]
        simp only [mul_comm]
      _ ≤ ∑ p ∈ S, ∑ r ∈ S, ((if r = p then (N : ℤ) else 0) + (D : ℤ)^2) :=
        sum_le_sum fun p hpS => sum_le_sum fun r hrS => hpair p hpS r hrS
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
        rw [sum_congr rfl fun p hpS => by rw [ite_eq_left hpS]]
        simp
        ring
  exact_mod_cast hlow.trans hhi

#print axioms nonsquare_sieve
end IntervalsTuran.LPS1988
