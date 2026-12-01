module
public import IntervalsTuran.OriginalProof.Section2.DyadicPrimesModFour
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumSieve
public import IntervalsTuran.OriginalProof.Section2.LPSQuantitativeWindows
public import IntervalsTuran.OriginalProof.Section2.LPSFamilyPaper

/-! For every prescribed girth g ≥ 5, and arbitrarily large orders, the LPS
graphs themselves realize the precise independence exponent on page 263. -/
@[expose] public section
noncomputable section
open Filter
open scoped MatrixGroups Classical
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2

private theorem separated_windows {g t p q : ℕ} (hg : 5 ≤ g) (ht : 2 ≤ t)
    (hp : p ≤ 2*t^8) (hq : t^(4*g-2) < q) : p < q := by
  have h1 : 2*t^8 ≤ t^9 := by
    rw [pow_succ t 8,mul_comm 2]
    exact Nat.mul_le_mul_left _ ht
  exact hp.trans_lt ((h1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt hq)

theorem exists_residue_in_windows {g t : ℕ} (hg : 5 ≤ g) (ht : 16 ≤ t)
    (hS : t^7 ≤ (dyadicPrimes (t^8)).card)
    (hB : t^(4*g-3) ≤ (dyadicPrimes (t^(4*g-2))).card) :
    ∃ (p : ℕ) (a : GeneralPSLAll.Parameters p), (t^8 < p ∧ p ≤ 2*t^8) ∧
      (t^(4*g-2) < a.q ∧ a.q ≤ 2*t^(4*g-2)) := by
  let S := dyadicPrimes (t^8)
  let B := dyadicPrimes (t^(4*g-2))
  by_contra hn
  apply dyadic_pair_sieve_contradiction hg ht hB hS
  apply nonsquare_sieve S B
  · exact fun p hp => (mem_dyadicPrimes.mp hp).2.1
  · intro p hp
    have h := (mem_dyadicPrimes.mp hp).2.2
    omega
  · exact fun p hp => (mem_dyadicPrimes.mp hp).1.2
  · intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_dyadicPrimes.mp hq).1.2)
  · intro q hq p hp
    obtain ⟨pwin,hpp,hp4⟩ := mem_dyadicPrimes.mp hp
    obtain ⟨qwin,hqp,hq4⟩ := mem_dyadicPrimes.mp hq
    have hpq := separated_windows hg (by omega) pwin.2 qwin.1
    letI : Fact p.Prime := ⟨hpp⟩
    letI : Fact q.Prime := ⟨hqp⟩
    have hcop := (Nat.coprime_primes hpp hqp).mpr hpq.ne
    have hz : ((q:ℤ):ZMod p) ≠ 0 := by
      rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
      exact (Nat.Prime.coprime_iff_not_dvd hpp).mp hcop
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    apply (legendreSym.eq_one_or_neg_one p hz).resolve_left
    intro hres
    have hrev : legendreSym q (p:ℤ) = 1 := by
      rw [legendreSym.quadratic_reciprocity_one_mod_four hp4 (by omega)]; exact hres
    exact hn ⟨p,⟨hpp,hp4,q,hqp,hq4,hrev⟩,pwin,qwin⟩

/-- Exact n^(1−1/(3g)) for each fixed g≥5, on (p+1)-regular simple LPS
graphs with both p and q arbitrarily large. -/
theorem prescribed_independence_exponent_large {g : ℕ} (hg : 5 ≤ g) (bound : ℕ) :
    ∃ (p : ℕ) (a : GeneralPSLAll.Parameters p), bound < p ∧ bound < a.q ∧
      (GeneralPSLAll.simpleGraph a).IsRegularOfDegree (p+1) ∧ g ≤ (GeneralPSLAll.simpleGraph a).girth ∧
      ((GeneralPSLAll.simpleGraph a).indepNum : ℝ) ≤
        (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*(g:ℝ))) := by
  let A : Set ℕ := {t | (16 ≤ t ∧ bound ≤ t ∧ 2^(g+1) ≤ t) ∧
    t^7 ≤ (dyadicPrimes (t^8)).card ∧ t^(4*g-3) ≤ (dyadicPrimes (t^(4*g-2))).card}
  have hA : ∀ᶠ t : ℕ in atTop, t ∈ A := by
    filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop bound,eventually_ge_atTop (2^(g+1)),
      dyadicPrimes_card_pow 8 (by decide),dyadicPrimes_card_pow (4*g-2) (by omega)] with t ht hb hq h1 h2
    exact ⟨⟨ht,hb,hq⟩,h1,by simpa [show 4*g-2-1=4*g-3 by omega] using h2⟩
  obtain ⟨t,⟨ht,hbound,hmax⟩,hS,hB⟩ := hA.exists
  obtain ⟨p,a,hp,hq⟩ := exists_residue_in_windows hg ht hS hB
  have hb : bound < p := (hbound.trans (Nat.le_self_pow (by decide : 8≠0) t)).trans_lt hp.1
  have hpq := separated_windows hg (by omega) hp.2 hq.1
  obtain ⟨hsize,hlen,hnum⟩ := quantitative_bounds_of_dyadic_parameters a hg hmax (by omega) hp.1 hp.2 hq.1 hq.2
  exact ⟨p,a,hb,hb.trans hpq,GeneralPSLAll.simpleGraph_isRegular a hsize,
    GeneralPSLAll.independence_exponent_of_parameters a (by omega) hsize hlen hnum⟩

end IntervalsTuran.LPS1988
