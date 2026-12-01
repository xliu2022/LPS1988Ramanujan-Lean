/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLGraph
public import Mathlib.Data.List.Chain

/-! # Girth when the PSL Cayley graph retains its generator labels

If two different generators have the same projective image, their two
directed edges are still distinguished. The girth of the labelled Cayley
multigraph is the shortest positive length of a reduced word returning to
the identity. The identity criterion uses the actual projective label map.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

def IsClosedReducedLength (a : Parameters p) (n : ℕ) : Prop :=
  0 < n ∧ ∃ w : LPSReducedWord a.degreePrime.pos n, wordProduct a w.1.1 = 1

theorem exists_closed_reduced_length (a : Parameters p) : ∃ n, IsClosedReducedLength a n := by
  have hc := card_lpsQuaternionShell_eq_prime_add_one a.degreePrime a.degreeModFour
  have hpos : 0 < (lpsQuaternionShell p).card := by rw [hc]; omega
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp hpos
  let t : LPSGeneratorIndex p := ⟨t0,ht0⟩
  let n := orderOf (label a t)
  let w : LPSReducedWord a.degreePrime.pos n :=
    ⟨⟨List.replicate n t, by simp⟩,
      List.isChain_replicate_of_rel _ (lpsGeneratorConjEquiv_ne a.degreePrime t).symm⟩
  refine ⟨n, (isOfFinOrder_of_finite _).orderOf_pos, w, ?_⟩
  simp [w,n,wordProduct]

open Classical in
def labelledGirth (a : Parameters p) : ℕ := Nat.find (exists_closed_reduced_length a)

theorem labelledGirth_spec (a : Parameters p) : IsClosedReducedLength a (labelledGirth a) := by
  classical
  exact Nat.find_spec (exists_closed_reduced_length a)

theorem labelledGirth_min (a : Parameters p) {n : ℕ} (h : IsClosedReducedLength a n) :
    labelledGirth a ≤ n := by
  classical
  exact Nat.find_min' _ h

theorem labelledGirth_pow_bound (a : Parameters p) : 4*a.q^2 ≤ p^(labelledGirth a) := by
  obtain ⟨hn,w,hw⟩ := labelledGirth_spec a
  exact reducedWord_length_bound a hn w hw

theorem labelledGirth_lower_bound (a : Parameters p) :
    2 * Real.log (a.q : ℝ) / Real.log (p : ℝ) ≤ (labelledGirth a : ℝ) :=
  GeneralLPS.log_length_bound_of_four_mul_sq_le_pow a.degreePrime.one_lt a.prime.pos (labelledGirth_pow_bound a)

theorem labelledGirth_le_simpleGirth (a : Parameters p) (ha : ¬ (simpleGraph a).IsAcyclic) : labelledGirth a ≤ (simpleGraph a).girth := by
  obtain ⟨u,w,hw,he⟩ := SimpleGraph.exists_girth_eq_length.mpr ha
  rw [he]
  exact labelledGirth_min a ⟨by have h := hw.three_le_length; omega,
    trailReducedWord a w hw.isTrail,wordPSL_closedWalk a w⟩

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
