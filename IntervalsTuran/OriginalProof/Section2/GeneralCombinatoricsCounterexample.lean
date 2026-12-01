/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLBipartite
public import IntervalsTuran.OriginalProof.Section2.PGLOrder
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A small-modulus obstruction to the uniform diameter bound
Theorem 5.1 of LPS (1988) is incompatible with the unrestricted parameters
in Section 2, already for the nonsquare pair `p=65537`, `q=5`. The determinant
bipartition has 120 vertices in total. Two distinct vertices of the same color
are not one step apart, while the printed upper bound is smaller than 2.
Forgetting repeated labels preserves walks between distinct vertices.
-/
@[expose] public section
set_option maxRecDepth 4096
open scoped MatrixGroups
namespace IntervalsTuran.LPS1988

open OriginalProof.Section2.GeneralPGL

/-- A pair of primes allowed by Section 2 of the paper. -/
def smallModulus65537 : Parameters 65537 where
  degreePrime := by norm_num
  degreeModFour := by decide
  q := 5
  prime := by decide
  modFour := by decide
  nonresidue := by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply (legendreSym.eq_neg_one_iff' 5).mpr
    change ¬ IsSquare (2 : ZMod 5)
    rintro ⟨x, hx⟩
    exact (by decide : ∀ y : ZMod 5, 2 ≠ y * y) x hx

private theorem pair_with_same_color {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsBipartite) (hn : 2 < Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ ¬G.Adj u v := by
  obtain ⟨c⟩ := hG
  by_contra! h
  have hi : Function.Injective c := by
    intro u v huv
    by_contra hne
    exact c.valid (h u v hne) huv
  have hc := Fintype.card_le_of_injective c hi
  simp only [Fintype.card_fin] at hc
  omega

private theorem ediam_ge_two_of_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsBipartite) (hn : 2 < Fintype.card V) : (2 : ℕ∞) ≤ G.ediam := by
  obtain ⟨u, v, hne, hna⟩ := pair_with_same_color G hG hn
  have hfar : (1 : ℕ∞) < G.edist u v := by
    apply lt_of_not_ge
    intro h
    exact (SimpleGraph.edist_le_one_iff_adj_or_eq (G := G)).mp h |>.elim hna hne
  have hh : ((1 : ℕ∞) + 1) ≤ G.edist u v := (ENat.add_one_le_iff (by simp)).mpr hfar
  exact hh.trans G.edist_le_ediam

/-- The actual projective Cayley graph has a pair of distinct vertices
at extended distance at least two, without any connectivity assumption. -/
theorem smallModulus_ediam_ge_two :
    (2 : ℕ∞) ≤ (simpleGraph smallModulus65537).ediam := by
  let G := simpleGraph smallModulus65537
  have hcard : Fintype.card PGL(2, ZMod smallModulus65537.q) = 120 := by
    rw [← Nat.card_eq_fintype_card, card_pgl_two_zmod]
    change 5 * (5^2-1) = 120
    decide
  exact ediam_ge_two_of_bipartite G (simpleGraph_bipartite _) (by omega)

/-- At `(65537,5)` the literal right-hand side in Theorem 5.1 is below 2. -/
theorem printed_diameter_upper_lt_two :
    2 * Real.log 120 / Real.log 65537 + 2 * Real.log 2 / Real.log 65537 + 1 < 2 := by
  have hlog : 0 < Real.log 65537 := Real.log_pos (by norm_num)
  have hsq : Real.log ((2 * 120 : ℝ)^2) < Real.log 65537 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at hsq
  rw [← add_div, ← lt_sub_iff_add_lt, div_lt_iff₀ hlog]
  norm_num at hsq ⊢
  linarith

/-- LPS Section 2 connectedness and the printed numerical Theorem 5.1
cannot both hold for this genuine projective graph. -/
theorem smallModulus_connected_incompatible_with_printed_diameter :
    ¬ ((simpleGraph smallModulus65537).Connected ∧
      ((simpleGraph smallModulus65537).diam : ℝ) ≤
        2 * Real.log 120 / Real.log 65537 + 2 * Real.log 2 / Real.log 65537 + 1) := by
  rintro ⟨hconn, hdiam⟩
  have hne := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hh := ENat.toNat_le_toNat smallModulus_ediam_ge_two hne
  have h2 : 2 ≤ (simpleGraph smallModulus65537).diam := by simpa [SimpleGraph.diam] using hh
  have h2' : (2 : ℝ) ≤ (simpleGraph smallModulus65537).diam := by exact_mod_cast h2
  exact not_lt_of_ge h2' (hdiam.trans_lt printed_diameter_upper_lt_two)
end IntervalsTuran.LPS1988
