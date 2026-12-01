/- Explicit witnesses for the small prescribed girths in the p. 263 exponent. -/
module
public import IntervalsTuran.OriginalProof.Section2.LPSFamilyPaper
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsPaper
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaperGroups

@[expose] public section
noncomputable section
set_option maxRecDepth 3000
open scoped MatrixGroups
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2.GeneralPSLAll

def explicitResidue (p q : ℕ) (hp : p.Prime) (hp4 : p%4=1)
    (hq : q.Prime) (hq4 : q%4=1) (r : ZMod q)
    (hn : (p:ZMod q) ≠ 0) (hr : (p:ZMod q) = r*r) : Parameters p := by
  letI : Fact q.Prime := ⟨hq⟩
  exact ⟨hp,hp4,q,hq,hq4,(legendreSym.eq_one_iff' q hn).mpr ⟨r,hr⟩⟩

def girthOneParameters : Parameters 89 :=
  explicitResidue 89 5 (by decide) (by decide) (by decide) (by decide) 2 (by decide) (by decide)

def girthTwoParameters : Parameters 61 :=
  explicitResidue 61 13 (by decide) (by decide) (by decide) (by decide) 3 (by decide) (by decide)

def girthFourParameters : Parameters 61 :=
  explicitResidue 61 241 (by decide) (by decide) (by decide) (by decide) 28 (by decide) (by decide)

private theorem order_witness {p : ℕ} (a : Parameters p) :
    Fintype.card PSL(2,ZMod a.q) = a.q*(a.q^2-1)/2 := by
  trans @Fintype.card PSL(2,ZMod a.q) (QuotientGroup.fintype (Subgroup.center SL(2,ZMod a.q)))
  · exact @Fintype.card_congr _ _ _ (QuotientGroup.fintype (Subgroup.center SL(2,ZMod a.q))) (Equiv.refl _)
  · exact QEC.Coding.TannerLiftedProduct.card_psl_two_zmod a.q (ne_of_gt a.two_lt)

private theorem sqrt61_bound : (15/4:ℝ) ≤ (61+1)/(2*Real.sqrt 61) := by
  have hpos : 0 < 2*Real.sqrt (61:ℝ) := by positivity
  apply (le_div_iff₀ hpos).mpr
  have h8 : Real.sqrt (61:ℝ) ≤ 8 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  linarith

theorem small_girth_one :
    1 ≤ (simpleGraph girthOneParameters).girth ∧
      ((simpleGraph girthOneParameters).indepNum : ℝ) ≤
        (Fintype.card PSL(2,ZMod girthOneParameters.q):ℝ)^(1-1/(3*(1:ℝ))) := by
  have hp := independent_and_chromatic_of_size girthOneParameters (by decide)
  have hcard : Fintype.card PSL(2,ZMod girthOneParameters.q) = 60 :=
    (order_witness _).trans (by decide)
  have hg := SimpleGraph.three_le_girth (fun h => not_bipartite girthOneParameters h.isBipartite)
  refine ⟨by omega,?_⟩
  rw [hcard]
  have hα := hp.1
  rw [hcard] at hα
  have hroot : Real.sqrt (89:ℝ) ≤ 19/2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have h13 : ((simpleGraph girthOneParameters).indepNum : ℝ) ≤ 13 := by
    norm_num at hα
    linarith
  refine h13.trans ?_
  rw [show (1-1/(3*(1:ℝ))) = (2:ℝ)*3⁻¹ by norm_num, Real.rpow_mul (by norm_num),
    Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)]
  norm_num

/-- The same collision-free 62-regular Cayley graph works at girths 2 and 3. -/
theorem small_girth_two_three (g : ℕ) (h2 : 2≤g) (h3 : g≤3) :
    (simpleGraph girthTwoParameters).IsRegularOfDegree 62 ∧ g ≤ (simpleGraph girthTwoParameters).girth ∧
      ((simpleGraph girthTwoParameters).indepNum : ℝ) ≤
        (Fintype.card PSL(2,ZMod girthTwoParameters.q):ℝ)^(1-1/(3*(g:ℝ))) := by
  have hc : Fintype.card PSL(2,ZMod girthTwoParameters.q) = 1092 :=
    (order_witness _).trans (by decide)
  have hroot : (1092:ℝ)^((6:ℝ)⁻¹) ≤ 15/4 := by
    rw [Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hsize : 2*61 < girthTwoParameters.q^2 := by decide
  have h := independence_exponent_of_parameters (g:=2) girthTwoParameters (by decide) hsize (by decide)
    (by rw [hc]; norm_num only [Nat.cast_ofNat,show (3:ℝ)*2=6 by norm_num,one_div]
        convert hroot.trans sqrt61_bound using 1 <;> norm_num [one_div])
  have hg := SimpleGraph.three_le_girth (fun h => not_bipartite girthTwoParameters h.isBipartite)
  refine ⟨simpleGraph_isRegular _ hsize,h3.trans hg,h.2.trans ?_⟩
  rw [hc]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  interval_cases g <;> norm_num

theorem small_girth_four :
    (simpleGraph girthFourParameters).IsRegularOfDegree 62 ∧ 4 ≤ (simpleGraph girthFourParameters).girth ∧
      ((simpleGraph girthFourParameters).indepNum : ℝ) ≤
        (Fintype.card PSL(2,ZMod girthFourParameters.q):ℝ)^(1-1/(3*(4:ℝ))) := by
  have hc : Fintype.card PSL(2,ZMod girthFourParameters.q) = 6998640 :=
    (order_witness _).trans (by decide)
  have hsize : 2*61 < girthFourParameters.q^2 := by decide
  refine ⟨simpleGraph_isRegular _ hsize,independence_exponent_of_parameters (g:=4) _ (by decide) hsize (by decide) ?_⟩
  rw [hc]
  have hroot : (6998640:ℝ)^((12:ℝ)⁻¹) ≤ 15/4 := by
    rw [Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  norm_num only [Nat.cast_ofNat,show (3:ℝ)*4=12 by norm_num,one_div]
  convert hroot.trans sqrt61_bound using 1 <;> norm_num [one_div]

/-- The exact introductory exponent for every positive small prescribed g. -/
theorem prescribed_independence_exponent_small (g : ℕ) (hg : 0<g) (hs : g≤4) :
    ∃ (p : ℕ) (a : Parameters p), g ≤ (simpleGraph a).girth ∧
      ((simpleGraph a).indepNum : ℝ) ≤ (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*(g:ℝ))) := by
  by_cases h1 : g=1
  · subst g; exact ⟨89,girthOneParameters,by simpa using small_girth_one⟩
  by_cases h4 : g=4
  · subst g; exact ⟨61,girthFourParameters,by simpa using small_girth_four.2⟩
  exact ⟨61,girthTwoParameters,(small_girth_two_three g (by omega) (by omega)).2⟩

end IntervalsTuran.LPS1988
