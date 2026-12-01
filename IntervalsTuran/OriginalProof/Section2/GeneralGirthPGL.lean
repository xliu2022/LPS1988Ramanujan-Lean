/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLBipartite
public import IntervalsTuran.OriginalProof.Section2.PGLOrder
public import Mathlib.NumberTheory.SumTwoSquares

/-! # The nonsquare case of LPS Theorem 3.4 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.GeneralPGL

open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

/-- Pick a representation with the odd coordinate first. -/
private theorem exists_two_square_generator (a : Parameters p) :
    ∃ x y : ℕ, Odd x ∧ x^2 + y^2 = p := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  obtain ⟨x,y,he⟩ := Nat.Prime.sq_add_sq (p := p) (by have h := a.degreeModFour; omega)
  by_cases hx : Odd x
  · exact ⟨x,y,hx,he⟩
  · refine ⟨y,x,?_,(add_comm _ _).trans he⟩
    by_contra hy
    have hex := (Nat.even_pow' (by decide : 2 ≠ 0)).mpr (Nat.not_odd_iff_even.mp hx)
    have hey := (Nat.even_pow' (by decide : 2 ≠ 0)).mpr (Nat.not_odd_iff_even.mp hy)
    have hpEven : Even p := he ▸ hex.add hey
    have hpOdd := a.degreePrime.odd_of_ne_two (by have h := a.degreeModFour; omega)
    exact (Nat.not_even_iff_odd.mpr hpOdd) hpEven

/-- A two-square generator has order greater than two after projective reduction:
if an axis coordinate vanished modulo q, the degree prime would be a square. -/
theorem exists_label_ne_inverse (a : Parameters p) :
    ∃ t : LPSGeneratorIndex p, label a t ≠ (label a t)⁻¹ := by
  obtain ⟨x,y,hx,hs⟩ := exists_two_square_generator a
  let b : LPSQuaternion := ⟨x,y,0,0⟩
  have hnorm : b.norm = p := by
    simp only [b,LPSQuaternion.norm,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact_mod_cast hs
  have hxpos : 0 < x := Nat.pos_of_ne_zero (fun he => by simp [he] at hx)
  let t : LPSGeneratorIndex p := ⟨b, (mem_lpsQuaternionShell_iff a.degreePrime.pos b).mpr
    ⟨hnorm, by change (0 : ℤ) < (x : ℤ); exact_mod_cast hxpos, hx.natCast⟩⟩
  refine ⟨t, ?_⟩
  intro he
  have hclosed : wordProduct a [t,t] = 1 := by
    simp only [wordProduct_cons,wordProduct_nil,mul_one]
    exact mul_eq_one_iff_eq_inv.mpr he
  have hdiv := ((wordProduct_eq_one_iff a [t,t]).mp hclosed).1
  have hb : (a.q : ℤ) ∣ (2*(x : ℤ)*y) := by
    convert hdiv using 1
    simp [t,b,LPSQuaternion.mul_b]
    ring
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ a.q).mpr hb
  have h2 : (2 : ZMod a.q) ≠ 0 := by
    change ((2 : ℕ) : ZMod a.q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) a.two_lt
  have heq : (x : ZMod a.q)^2 + (y : ZMod a.q)^2 = (p : ZMod a.q) := by
    simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod a.q)) hs
  have hns := (legendreSym.eq_neg_one_iff' a.q).mp a.nonresidue
  have hprod : (2 : ZMod a.q)*x*y = 0 := by simpa using hz
  rcases mul_eq_zero.mp hprod with h2x | hy
  · have hx' := (mul_eq_zero.mp h2x).resolve_left h2
    exact hns ⟨y, by simpa [hx',pow_two] using heq.symm⟩
  · exact hns ⟨x, by simpa [hy,pow_two] using heq.symm⟩

/-- The actual simple graph has a cycle even when labels can collide. -/
theorem simpleGraph_not_isAcyclic (a : Parameters p) : ¬ (simpleGraph a).IsAcyclic := by
  apply (cayley a).simpleGraph_not_isAcyclic
  classical
  obtain ⟨t, ht⟩ := exists_label_ne_inverse a
  have hmem : label a t ∈ generators a :=
    Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  have hinv := inv_mem a hmem
  change 2 ≤ (generators a).card
  have h := Finset.card_le_card (show {label a t, (label a t)⁻¹} ⊆ generators a by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem
    · exact hinv)
  simpa [ht] using h

/-- LPS Theorem 3.4 on the true PGL graph, for all nonsquare parameters. -/
theorem simpleGraph_girth_pow_bound (a : Parameters p) :
    a.q^4 ≤ 4 * p^(simpleGraph a).girth :=
  girth_pow_of_not_acyclic a (simpleGraph_not_isAcyclic a)

theorem simpleGraph_girth_lower_bound (a : Parameters p) :
    (4 * Real.log (a.q : ℝ) - Real.log 4) / Real.log (p : ℝ) ≤
      ((simpleGraph a).girth : ℝ) :=
  girth_lower_bound_of_not_acyclic a (simpleGraph_not_isAcyclic a)

theorem cayley_order (a : Parameters p) : (cayley a).order = a.q * (a.q^2 - 1) := by
  change Fintype.card PGL(2, ZMod a.q) = _
  rw [← Nat.card_eq_fintype_card, IntervalsTuran.LPS1988.card_pgl_two_zmod]

end IntervalsTuran.OriginalProof.Section2.GeneralPGL
