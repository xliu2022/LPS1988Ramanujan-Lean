/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.PrimeSequence
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsHoffman

/-! # The quantitative introductory assertion for each sufficiently large prescribed girth
Take p=5 and choose a prime q congruent to 1 modulo 20 between (√5)^g and
2(√5)^g using the prime number theorem in arithmetic progressions. The strict
improvement in Hoffman's independence ratio absorbs that factor 2. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Topology
open Filter
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct

private def parametersOfCongruence {q : ℕ} (hq : q.Prime) (hprog : q ≡ 1 [MOD 20])
    (hlarge : 10<q) : Parameters 5 := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide,by decide,q,hq,Nat.mod_eq_of_modEq (hprog.of_dvd (by decide : 4∣20)) (by decide),?_⟩
  rw [legendreSym.quadratic_reciprocity_one_mod_four (by decide : 5%4=1) (by omega)]
  have hz : (q : ZMod 5) = 1 := by
    exact (ZMod.natCast_eq_natCast_iff q 1 5).mpr (hprog.of_dvd (by decide : 5∣20))
  apply (legendreSym.eq_one_iff' 5 (by rw [hz]; exact one_ne_zero)).mpr
  exact ⟨1, by simpa using hz⟩

/-- The exponent uses the prescribed integer g, independently of the actual
girth of the graph supplied by the construction. -/
theorem prescribed_girth_of_representation
    (hb : ∀ a : Parameters 5, LabelledHecke.RepresentationEstimate 5 a.q) :
    ∀ᶠ g : ℕ in atTop, ∃ a : Parameters 5,
      (simpleGraph a).IsRegularOfDegree 6 ∧ g ≤ (simpleGraph a).girth ∧
      ((simpleGraph a).indepNum : ℝ) ≤ (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*(g:ℝ))) := by
  let r : ℝ := Real.sqrt 5
  let B : ℝ := 9/4
  have hr0 : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r^2=5 := Real.sq_sqrt (by norm_num)
  have hr1 : 1<r := by nlinarith
  have hrB : r<B := by dsimp [B]; nlinarith
  have hB : 0<B := hr0.trans hrB
  have hT := tendsto_pow_atTop_atTop_of_one_lt hr1
  have hR := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr0).mpr hrB)
  have hP := multiplicativelyDense_primeProgression (modulus:=20) (residue:=1) (by decide) (by decide) 1 (by norm_num)
  filter_upwards [hT.eventually hP, hT.eventually_ge_atTop 10, hR.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ)] with g hq hlarge hgap hg
  obtain ⟨q, ⟨hprime,hprog⟩,hl,hu⟩ := hq
  have hqbig : 10<q := by exact_mod_cast hlarge.trans_lt hl
  let a := parametersOfCongruence hprime hprog hqbig
  have haq : a.q=q := rfl
  have hsize : 2*5<a.q^2 := by rw [haq]; nlinarith
  refine ⟨a,simpleGraph_isRegular a hsize,?_,?_⟩
  · have hgq := Real.log_le_log (pow_pos hr0 g) hl.le
    change Real.log ((Real.sqrt 5)^g) ≤ Real.log (q:ℝ) at hgq
    rw [Real.log_pow,Real.log_sqrt (by norm_num)] at hgq
    have hll := simpleGraph_girth_lower_bound a hsize
    change 2*Real.log (q:ℝ) / Real.log 5 ≤ ((simpleGraph a).girth:ℝ) at hll
    have hlog : 0<Real.log 5 := Real.log_pos (by norm_num)
    have hgl : (g:ℝ) ≤ 2*Real.log q / Real.log 5 := by
      apply (le_div_iff₀ hlog).mpr; linarith
    exact_mod_cast hgl.trans hll
  · let n : ℝ := Fintype.card PSL(2,ZMod a.q)
    have hn : 0<n := by dsimp [n]; exact_mod_cast Fintype.card_pos
    have hc : Fintype.card PSL(2,ZMod a.q) ≤ q^3 := by
      change (cayley a).order ≤ q^3
      rw [cayley_order,haq]
      calc
        q*(q^2-1)/2 ≤ q*(q^2-1) := Nat.div_le_self _ _
        _ ≤ q*q^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = _ := by ring
    have hqB : (q:ℝ) ≤ B^g := by
      rw [div_pow,le_div_iff₀ (pow_pos hr0 g)] at hgap
      norm_num at hu
      exact hu.trans hgap
    have hnB : n ≤ B^(3*g) := calc
      _ ≤ (q:ℝ)^3 := by dsimp only [n]; exact_mod_cast hc
      _ ≤ (B^g)^3 := pow_le_pow_left₀ (by positivity) hqB 3
      _ = _ := by rw [←pow_mul,Nat.mul_comm]
    have hBg : (0:ℝ) < 3*g := by positivity
    have hsmall : n^(1/(3*(g:ℝ))) ≤ B := by
      apply (Real.rpow_le_iff_le_log hn hB).mpr
      have hh := Real.log_le_log hn hnB
      rw [Real.log_pow] at hh
      push_cast at hh
      rw [one_div,←div_eq_inv_mul,div_le_iff₀ hBg]
      linarith
    have hind := hoffman_of_representation a hsize (hb a)
    have hconst : 2*r / (6+2*r) ≤ B⁻¹ := by
      rw [←one_div,div_le_div_iff₀ (by linarith) hB]
      dsimp [B]; nlinarith
    change ((simpleGraph a).indepNum:ℝ) ≤ n^(1-1/(3*(g:ℝ)))
    rw [Real.rpow_sub hn,Real.rpow_one]
    calc
      _ ≤ 2*r / (6+2*r) * n := by simpa only [Nat.cast_ofNat,show (5:ℝ)+1=6 by norm_num] using hind
      _ ≤ B⁻¹*n := mul_le_mul_of_nonneg_right hconst hn.le
      _ = n/B := (div_eq_inv_mul ..).symm
      _ ≤ _ := div_le_div_of_nonneg_left hn.le (Real.rpow_pos_of_pos hn _) hsmall

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
