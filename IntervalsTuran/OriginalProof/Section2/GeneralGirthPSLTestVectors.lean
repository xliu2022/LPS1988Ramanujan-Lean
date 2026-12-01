/- Short representatives of two explicit projective quaternion classes. -/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct
open QEC.Coding.BalancedProduct.LPSArithmetic
variable {p : ℕ}

private theorem short_word_at (a : Parameters p) (hc : (simpleGraph a).Connected)
    (t : LPSQuaternion) (s : ZMod a.q) (hs : s ≠ 0)
    (ht : (t.norm : ZMod a.q) = s*s) :
    ∃ w : List (LPSGeneratorIndex p), w.length ≤ (simpleGraph a).diam ∧
      (a.q:ℤ) ∣ (lpsQuaternionWordProduct w*t.conj).b ∧
      (a.q:ℤ) ∣ (lpsQuaternionWordProduct w*t.conj).c ∧
      (a.q:ℤ) ∣ (lpsQuaternionWordProduct w*t.conj).d := by
  let nt : lpsQuaternionAwaySubmonoid a.q := ⟨t,isUnit_iff_ne_zero.mpr (ht ▸ mul_ne_zero hs hs)⟩
  let ct : lpsQuaternionAwaySubmonoid a.q := ⟨t.conj,by
    change IsUnit (t.conj.norm:ZMod a.q)
    rw [LPSQuaternion.norm_conj,ht]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hs hs)⟩
  have hmem : lpsQuaternionAwayPGL a.q nt ∈ (Matrix.ProjectiveSpecialLinearGroup.toPGL
      (n := Fin 2) (R := ZMod a.q)).range := by
    apply (projectiveDetIsSquare_iff_mem_range_toPGL _).mp
    apply (projectiveDetIsSquare_mk_iff (lpsQuaternionAwayGL a.q nt)).mpr
    refine ⟨Units.mk0 s hs,Units.ext ?_⟩
    change (lpsQuaternionMatrix a.q t).det = s*s
    rw [det_lpsQuaternionMatrix,ht]
  obtain ⟨g,hg⟩ := hmem
  obtain ⟨w,_,hlen⟩ := hc.exists_path_of_dist 1 g
  have hwd : w.length ≤ (simpleGraph a).diam :=
    hlen ▸ SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hc)
  let v := walkGeneratorWord a w
  have hv : wordProduct a v = g := by simpa [v] using wordPSL_walkGeneratorWord a w
  have he : lpsQuaternionAwayPGL a.q (awayWord a v) = lpsQuaternionAwayPGL a.q nt := by
    rw [← wordProduct_eq_away,hv,hg]
  have hm : lpsQuaternionAwayPGL a.q (nt*ct) = 1 := by
    rw [GeneralPGL.projective_eq_one_iff a.q a.two_lt]
    change (a.q:ℤ) ∣ (t*t.conj).b ∧ (a.q:ℤ) ∣ (t*t.conj).c ∧ (a.q:ℤ) ∣ (t*t.conj).d
    simp [LPSQuaternion.mul_conj_self,lpsScaleQuaternion]
  have hret : lpsQuaternionAwayPGL a.q (awayWord a v*ct) = 1 := by rw [map_mul,he,← map_mul,hm]
  have hd := (GeneralPGL.projective_eq_one_iff a.q a.two_lt _).mp hret
  change (a.q:ℤ) ∣ ((awayWord a v).val*t.conj).b ∧
    (a.q:ℤ) ∣ ((awayWord a v).val*t.conj).c ∧ (a.q:ℤ) ∣ ((awayWord a v).val*t.conj).d at hd
  rw [awayWord_val] at hd
  exact ⟨v,(walkGeneratorWord_length a w).le.trans hwd,hd⟩

/-- Short words reaching the quaternion i and the Hurwitz unit (1+i+j+k)/2 projectively. -/
theorem exists_diameter_test_words (a : Parameters p) (hc : (simpleGraph a).Connected) :
    ∃ wi wh : List (LPSGeneratorIndex p),
      wi.length ≤ (simpleGraph a).diam ∧ wh.length ≤ (simpleGraph a).diam ∧
      (a.q:ℤ) ∣ (lpsQuaternionWordProduct wi).a ∧
      (a.q:ℤ) ∣ (lpsQuaternionWordProduct wi).c ∧
      (a.q:ℤ) ∣ (lpsQuaternionWordProduct wi).d ∧
      (a.q:ℤ) ∣ ((lpsQuaternionWordProduct wh).b-(lpsQuaternionWordProduct wh).a) ∧
      (a.q:ℤ) ∣ ((lpsQuaternionWordProduct wh).c-(lpsQuaternionWordProduct wh).a) ∧
      (a.q:ℤ) ∣ ((lpsQuaternionWordProduct wh).d-(lpsQuaternionWordProduct wh).a) := by
  have htwo : (2:ZMod a.q) ≠ 0 := by
    change ((2:ℕ):ZMod a.q) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) a.two_lt
  obtain ⟨wi,hwi,hib,hic,hid⟩ := short_word_at a hc ⟨0,1,0,0⟩ 1 one_ne_zero
    (by norm_num [LPSQuaternion.norm])
  obtain ⟨wh,hwh,hhb,hhc,hhd⟩ := short_word_at a hc ⟨1,1,1,1⟩ 2 htwo
    (by norm_num [LPSQuaternion.norm])
  simp only [LPSQuaternion.mul_b,LPSQuaternion.mul_c,LPSQuaternion.mul_d,
    LPSQuaternion.conj,neg_zero,mul_zero,mul_one,mul_neg,zero_add,add_zero,
    sub_zero,sub_neg_eq_add,dvd_neg] at hib hic hid hhb hhc hhd
  refine ⟨wi,wh,hwi,hwh,hib,hid,hic,?_⟩
  have hcop : IsCoprime (a.q:ℤ) 2 :=
    (Nat.coprime_two_right.mpr (a.prime.odd_of_ne_two (ne_of_gt a.two_lt))).isCoprime
  refine ⟨hcop.dvd_of_dvd_mul_left ?_,hcop.dvd_of_dvd_mul_left ?_,hcop.dvd_of_dvd_mul_left ?_⟩
  · convert dvd_add hhb hhc using 1 <;> ring
  · convert dvd_add hhc hhd using 1 <;> ring
  · convert dvd_add hhb hhd using 1 <;> ring

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
