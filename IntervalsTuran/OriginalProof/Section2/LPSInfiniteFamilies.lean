module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGL
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsProjective
public import Mathlib.NumberTheory.PrimesCongruentOne

/-! The extremal graph families in the introduction to LPS. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct

/-- There are arbitrarily large moduli of nonsquare type for every admissible degree prime. -/
theorem GeneralPGL.exists_parameters_gt {p : ℕ} (hp : p.Prime) (hp4 : p%4=1) (B : ℕ) :
    ∃ a : GeneralPGL.Parameters p, B < a.q := by
  letI : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hc : Nat.Coprime 4 p := (show p.Coprime 4 from by
    simpa using ho.coprime_two_right.pow_right 2).symm
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; omega)
  let t := Nat.chineseRemainder hc 1 (u : ZMod p).val
  have hgc (a b m : ℕ) (h : a ≡ b [MOD m]) (h' : b.Coprime m) : a.Coprime m := by
    change a.gcd m=1
    exact h.gcd_eq.trans h'
  have ht : t.val.Coprime (4*p) := (hgc _ _ _ t.property.1 (by simp)).mul_right
    (hgc _ _ _ t.property.2 (ZMod.val_coe_unit_coprime u))
  obtain ⟨q,hq,hqp,hqa⟩ := Nat.forall_exists_prime_gt_and_modEq B (mul_ne_zero (by decide : (4:ℕ)≠0) hp.ne_zero) ht
  letI : Fact q.Prime := ⟨hqp⟩
  have h4 : q % 4 = 1 := Nat.mod_eq_of_modEq
    ((hqa.of_dvd (by simp : 4 ∣ 4*p)).trans t.property.1) (by decide)
  have hqu : (q : ZMod p) = u := by
    rw [← ZMod.natCast_zmod_val (u : ZMod p)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hqa.of_dvd (by simp : p ∣ 4*p)).trans t.property.2)
  refine ⟨⟨hp,hp4,q,hqp,h4,?_⟩,hq⟩
  rw [legendreSym.quadratic_reciprocity_one_mod_four hp4 (by omega)]
  simpa [legendreSym, hqu] using hu

/-- A finite-size version of the factor 4/3 in the introduction. -/
theorem GeneralPGL.girth_four_thirds {p : ℕ} (a : GeneralPGL.Parameters p) :
    ((4/3:ℝ) * Real.log ((cayley a).order : ℝ) - Real.log 4) / Real.log (p:ℝ)
       ≤ ((simpleGraph a).girth : ℝ) := by
  apply le_trans _ (simpleGraph_girth_lower_bound a)
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast a.degreePrime.one_lt.le))
  have hle : (cayley a).order ≤ a.q^3 := by
    rw [cayley_order]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (by ring_nf; rfl)
  have ho : 0 < (cayley a).order := Fintype.card_pos
  have hl := Real.log_le_log (by exact_mod_cast ho : (0:ℝ)<(cayley a).order)
    (by exact_mod_cast hle : ((cayley a).order:ℝ) ≤ (a.q:ℝ)^3)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith

theorem GeneralPSLAll.large_girth_chromatic_of_representation
    (rep : ∀ (p : ℕ) (a : GeneralPSLAll.Parameters p), LabelledHecke.RepresentationEstimate p a.q)
    (g k : ℕ) : ∃ (p : ℕ) (a : GeneralPSLAll.Parameters p),
      (simpleGraph a).IsRegularOfDegree (p+1) ∧ g ≤ (simpleGraph a).girth ∧
      k ≤ (simpleGraph a).chromaticNumber.toNat ∧
      k * (simpleGraph a).indepNum ≤ Fintype.card PSL(2,ZMod a.q) := by
  obtain ⟨p,hp,hbig,hmod⟩ := Nat.exists_prime_gt_modEq_one (4*k^2) (by decide : (4:ℕ)≠0)
  have hp4 := Nat.mod_eq_of_modEq hmod (by decide)
  obtain ⟨t,ht⟩ := exists_lpsResiduePrime_gt hp hp4 (p^g+2*p)
  let a := ofResiduePrime t
  have ht' : p^g+2*p < a.q := ht
  have hsize : 2*p < a.q^2 := by nlinarith only [ht', sq_nonneg (a.q-1:ℤ), a.prime.two_le, Nat.zero_le (p^g)]
  have hcycle := (cayley a).simpleGraph_not_isAcyclic (by
    rw [cayley_valency a hsize]; have := hp.two_le; omega)
  have hpow := girth_pow_of_not_acyclic a hcycle
  have hg : g ≤ (simpleGraph a).girth := by
    by_contra! h
    have hh := Nat.pow_le_pow_right hp.pos h.le
    nlinarith only [hh,hpow,ht',sq_nonneg (a.q-1:ℤ),a.prime.two_le]
  obtain ⟨_,hind,hchrom⟩ := sectionFive_of_representation a hsize (rep p a)
  have hk : (4:ℝ)*k^2 < p := by exact_mod_cast hbig
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hr := Real.sq_sqrt hp'.le
  have hkr : 2*(k:ℝ) < Real.sqrt p := by
    nlinarith [Real.sqrt_nonneg (p:ℝ), (show 0 ≤ (k:ℝ) by positivity)]
  have H : (k:ℝ)*(2*Real.sqrt p) ≤ (p:ℝ)+1 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (p:ℝ)) (sub_nonneg.mpr hkr.le)]
  have hden : 0 < 2 * Real.sqrt (p:ℝ) := by positivity
  have hratio : (k:ℝ) * (2*Real.sqrt p / (p+1)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]; exact H
  refine ⟨p,a,simpleGraph_isRegular a hsize,hg,?_,?_⟩
  · exact_mod_cast (le_trans ((le_div_iff₀ hden).mpr H) hchrom)
  · have hi := mul_le_mul_of_nonneg_left hind (show (0:ℝ) ≤ k by positivity)
    rw [← mul_assoc] at hi
    exact_mod_cast hi.trans (le_trans (mul_le_mul_of_nonneg_right hratio (by positivity)) (one_mul _).le)

end IntervalsTuran.OriginalProof.Section2
