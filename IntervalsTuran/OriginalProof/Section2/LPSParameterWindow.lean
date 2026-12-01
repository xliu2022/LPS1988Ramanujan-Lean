module
public import IntervalsTuran.OriginalProof.Section2.LPSInfiniteFamilies

/-! Explicit sufficient numerical hypotheses for the independence exponent on p. 263. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll

theorem independence_exponent_of_representation {p g : ℕ} (a : Parameters p)
    (hg : 0 < g) (hsize : 2*p < a.q^2) (hlength : p^(g-1) < 4*a.q^2)
    (horder : (Fintype.card PSL(2,ZMod a.q) : ℝ)^(1/(3*(g:ℝ))) ≤
      ((p:ℝ)+1)/(2*Real.sqrt p)) (hr : LabelledHecke.RepresentationEstimate p a.q) :
    g ≤ (simpleGraph a).girth ∧ ((simpleGraph a).indepNum : ℝ) ≤
      (Fintype.card PSL(2,ZMod a.q) : ℝ)^(1-1/(3*(g:ℝ))) := by
  have ha := (cayley a).simpleGraph_not_isAcyclic (by
    rw [cayley_valency a hsize]; have := a.degreePrime.two_le; omega)
  let N := (Fintype.card PSL(2,ZMod a.q) : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hp : (0:ℝ) < p := by exact_mod_cast a.degreePrime.pos
  have hθ : 0 < 2*Real.sqrt (p:ℝ) := by positivity
  have hd : 0 < (p:ℝ)+1 := by positivity
  have hα := (sectionFive_of_representation a hsize hr).2.1
  change ((simpleGraph a).indepNum : ℝ) ≤ 2*Real.sqrt p / ((p:ℝ)+1) * N at hα
  change N^(1/(3*(g:ℝ))) ≤ _ at horder
  constructor
  · have hb := girth_pow_of_not_acyclic a ha
    by_contra! h
    have hle := Nat.pow_le_pow_right a.degreePrime.pos (show (simpleGraph a).girth ≤ g-1 by omega)
    omega
  · change _ ≤ N^(1-1/(3*(g:ℝ)))
    rw [Real.rpow_sub hN,Real.rpow_one]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hN _)).mpr
    calc
      _ ≤ (2*Real.sqrt p / ((p:ℝ)+1)*N) * (((p:ℝ)+1)/(2*Real.sqrt p)) :=
        mul_le_mul hα horder (Real.rpow_pos_of_pos hN _).le (by positivity)
      _ = N := by field_simp
end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
