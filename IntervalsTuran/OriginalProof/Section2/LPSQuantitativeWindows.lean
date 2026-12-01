module
public import IntervalsTuran.OriginalProof.Section2.LPSParameterWindow
/-! Arithmetic of the prime windows for the last quantitative assertion on p. 263. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.LPS1988

/-- With p at scale t⁸ and q at scale t^(4g−2), there are too many candidate
pairs for the quadratic-character second-moment obstruction. -/
theorem dyadic_pair_sieve_contradiction {g t b s : ℕ} (hg : 5≤g) (ht : 16≤t)
    (hb : t^(4*g-3) ≤ b) (hs : t^7 ≤ s) :
    ¬ (b*s^2 ≤ (2*t^(4*g-2)+1)*s + (2*t^8)^2*s^2) := by
  let u := t^(4*g-3)
  have ut : t^(4*g-2) = u*t := by dsimp [u]; rw [← pow_succ]; congr 1 <;> omega
  have hup : 0 < u := pow_pos (by omega) _
  have htp : 0<t := by omega
  have ht7 : 8*t ≤ t^7 := by
    have h1 := Nat.pow_le_pow_left (show 2 ≤ t by omega) 6
    rw [show (7:ℕ)=6+1 by rfl,pow_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have hN : 2*(2*t^(4*g-2)+1) < b*s := by
    rw [ut]
    calc
      _ < u*(8*t) := by nlinarith [Nat.mul_le_mul (show 1≤u by omega) (show 16≤t from ht)]
      _ ≤ b*s := Nat.mul_le_mul hb (ht7.trans hs)
  have hD : 2*(2*t^8)^2 < b := by
    have h16 : 0<t^16 := pow_pos htp _
    calc
      _ = 8*t^16 := by ring
      _ < t^17 := by rw [pow_succ t 16]; nlinarith [Nat.mul_lt_mul_of_pos_right (show 8<t by omega) h16]
      _ ≤ t^(4*g-3) := Nat.pow_le_pow_right htp (by omega)
      _ ≤ b := hb
  have hsp : 0<s := (pow_pos htp 7).trans_le hs
  have h1 := Nat.mul_lt_mul_of_pos_right hN hsp
  have h2 := Nat.mul_lt_mul_of_pos_right hD (pow_pos hsp 2)
  nlinarith only [h1,h2]

open OriginalProof.Section2

theorem quantitative_bounds_of_dyadic_parameters {p g t : ℕ} (a : GeneralPSLAll.Parameters p)
    (hg : 5 ≤ g) (ht : 2^(g+1) ≤ t) (ht0 : 2 ≤ t)
    (hpL : t^8 < p) (hpU : p ≤ 2*t^8) (hqL : t^(4*g-2) < a.q)
    (hqU : a.q ≤ 2*t^(4*g-2)) :
    2*p < a.q^2 ∧ p^(g-1) < 4*a.q^2 ∧
    (Fintype.card PSL(2,ZMod a.q) : ℝ)^(1/(3*(g:ℝ))) ≤ ((p:ℝ)+1)/(2*Real.sqrt p) := by
  have htpos : 0<t := by omega
  have hsize : 2*p < a.q^2 := by
    have h1 : 4*t^8 ≤ t^10 := by
      rw [show (10:ℕ)=8+2 by decide,pow_add]
      rw [Nat.mul_comm 4]
      exact Nat.mul_le_mul_left (t^8) (Nat.pow_le_pow_left ht0 2)
    have h2 := Nat.pow_le_pow_right htpos (show 10 ≤ 4*g-2 by omega)
    have h3 := Nat.le_self_pow (by decide : 2≠0) a.q
    omega
  have hlength : p^(g-1) < 4*a.q^2 := by
    calc
      p^(g-1) ≤ (2*t^8)^(g-1) := Nat.pow_le_pow_left hpU _
      _ = 2^(g-1)*t^(8*(g-1)) := by rw [mul_pow,pow_mul]
      _ ≤ t*t^(8*(g-1)) := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) (show g-1≤g+1 by omega)).trans ht)
      _ = t^(8*(g-1)+1) := by rw [pow_succ, mul_comm]
      _ ≤ t^((4*g-2)*2) := Nat.pow_le_pow_right htpos (by omega)
      _ = (t^(4*g-2))^2 := pow_mul _ _ _
      _ < a.q^2 := Nat.pow_lt_pow_left hqL (by decide)
      _ ≤ 4*a.q^2 := by omega
  refine ⟨hsize,hlength,?_⟩
  have hq : 2^g*a.q ≤ (t^4)^g := by
    calc
      _ ≤ 2^g*(2*t^(4*g-2)) := Nat.mul_le_mul_left _ hqU
      _ = 2^(g+1)*t^(4*g-2) := by rw [pow_succ]; ring
      _ ≤ t*t^(4*g-2) := Nat.mul_le_mul_right _ ht
      _ = t^((4*g-2)+1) := by rw [pow_succ,mul_comm]
      _ ≤ t^(4*g) := Nat.pow_le_pow_right htpos (by omega)
      _ = _ := pow_mul _ _ _
  have hq' : (a.q:ℝ) ≤ ((t:ℝ)^4/2)^g := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast (mul_comm a.q (2^g) ▸ hq : a.q*2^g ≤ (t^4)^g)
  have hcard : Fintype.card PSL(2,ZMod a.q) ≤ a.q^3 := by
    rw [← Nat.card_eq_fintype_card]
    have he : Nat.card PSL(2,ZMod a.q) = (GeneralPSLAll.cayley a).order := Nat.card_eq_fintype_card
    rw [he,GeneralPSLAll.cayley_order]
    exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by ring_nf; rfl))
  let c : ℝ := (t:ℝ)^4/2
  have hc : 0<c := by dsimp [c]; positivity
  have hm : 0<(3:ℝ)*g := by exact_mod_cast (show 0<3*g by omega)
  have hN : (Fintype.card PSL(2,ZMod a.q) : ℝ) ≤ c^((3:ℝ)*g) := by
    rw [show (3:ℝ)*g=((g*3:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    exact (show (Fintype.card PSL(2,ZMod a.q) : ℝ) ≤ (a.q:ℝ)^3 by exact_mod_cast hcard).trans
      (pow_le_pow_left₀ (by positivity) hq' 3)
  have hr := Real.rpow_le_rpow (by positivity) hN (show 0≤1/((3:ℝ)*g) by positivity)
  rw [← Real.rpow_mul hc.le, mul_one_div_cancel hm.ne',Real.rpow_one] at hr
  apply hr.trans
  have hbase : (t:ℝ)^4 ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]; exact_mod_cast hpL.le
  have hp : (0:ℝ)<p := by exact_mod_cast a.degreePrime.pos
  apply (le_div_iff₀ (show 0<2*Real.sqrt (p:ℝ) by positivity)).mpr
  dsimp [c]
  calc
    _ = (t:ℝ)^4*Real.sqrt p := by ring
    _ ≤ (Real.sqrt p)^2 := by simpa only [pow_two] using (mul_le_mul_of_nonneg_right hbase (Real.sqrt_nonneg (p:ℝ)))
    _ ≤ _ := by rw [Real.sq_sqrt hp.le]; linarith

end IntervalsTuran.LPS1988
