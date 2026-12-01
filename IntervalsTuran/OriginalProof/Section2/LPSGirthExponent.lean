module
public import IntervalsTuran.OriginalProof.Section2.LPSParameterWindow

/-! The order-versus-girth estimate underlying the quantitative assertion on p. 263. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll

theorem order_root_le_sqrt_degree {p : ℕ} (a : Parameters p) (hsize : 2*p < a.q^2) :
    (Fintype.card PSL(2,ZMod a.q) : ℝ)^(1/(3*((simpleGraph a).girth:ℝ))) ≤ Real.sqrt p := by
  have hq : (1:ℝ) < a.q := by exact_mod_cast a.prime.one_lt
  have hp : (1:ℝ) < p := by exact_mod_cast a.degreePrime.one_lt
  have hlq := Real.log_pos hq
  have hlp := Real.log_pos hp
  have hg := (div_le_iff₀ hlp).mp (simpleGraph_girth_lower_bound a hsize)
  have hgpos : 0 < ((simpleGraph a).girth:ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hlp.le
    linarith
  have hN : (0:ℝ) < Fintype.card PSL(2,ZMod a.q) := by exact_mod_cast Fintype.card_pos
  have hcard : Fintype.card PSL(2,ZMod a.q) ≤ a.q^3 := by
    rw [← Nat.card_eq_fintype_card]
    have he : Nat.card PSL(2,ZMod a.q) = (cayley a).order := Nat.card_eq_fintype_card
    rw [he,cayley_order]
    exact le_trans (Nat.div_le_self _ _) ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by ring_nf; rfl))
  have hl := Real.log_le_log hN (show (Fintype.card PSL(2,ZMod a.q) : ℝ) ≤ (a.q:ℝ)^3 by
    exact_mod_cast hcard)
  rw [Real.log_pow] at hl
  norm_num at hl
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN,Real.rpow_def_of_pos (zero_lt_one.trans hp),
    Real.exp_le_exp]
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- At p=5, Hoffman's independence ratio implies the advertised power saving
with the actual girth in the exponent. This holds on every collision-free modulus. -/
theorem actual_girth_independence_of_hoffman (a : Parameters 5) (hsize : 2*5 < a.q^2)
    (H : ((simpleGraph a).indepNum:ℝ) ≤ 2*Real.sqrt 5/(6+2*Real.sqrt 5) * Fintype.card PSL(2,ZMod a.q)) :
    ((simpleGraph a).indepNum:ℝ) ≤ (Fintype.card PSL(2,ZMod a.q):ℝ)^(1-1/(3*((simpleGraph a).girth:ℝ))) := by
  let N := (Fintype.card PSL(2,ZMod a.q):ℝ)
  have hN : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hrt := order_root_le_sqrt_degree a hsize
  change N^_ ≤ Real.sqrt 5 at hrt
  have H' : (2*Real.sqrt 5/(6+2*Real.sqrt 5))*Real.sqrt 5 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have h2 : (2:ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(5:ℝ))]
  change _ ≤ N^_
  rw [Real.rpow_sub hN,Real.rpow_one]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hN _)).mpr
  calc
    _ ≤ (2*Real.sqrt 5/(6+2*Real.sqrt 5)*N) * Real.sqrt 5 :=
      mul_le_mul H hrt (Real.rpow_pos_of_pos hN _).le (by positivity)
    _ = (2*Real.sqrt 5/(6+2*Real.sqrt 5)*Real.sqrt 5)*N := by ring
    _ ≤ N := (mul_le_mul_of_nonneg_right H' hN.le).trans (one_mul N).le

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
