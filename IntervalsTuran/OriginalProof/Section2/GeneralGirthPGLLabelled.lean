/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGL
public import Mathlib.Data.List.Chain

/-! # Girth when the PGL Cayley graph retains its generator labels

If two different generators have the same projective image, their two
directed edges are still distinguished. The girth of the labelled Cayley
multigraph is the shortest positive length of a reduced word returning to
the identity. The identity criterion uses the actual projective label map.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.GeneralPGL
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

def IsClosedReducedLength (a : Parameters p) (n : ℕ) : Prop :=
  0 < n ∧ ∃ w : LPSReducedWord a.degreePrime.pos n, wordProduct a w.1.1 = 1

theorem exists_closed_reduced_length (a : Parameters p) : ∃ n, IsClosedReducedLength a n := by
  obtain ⟨t,_⟩ := exists_label_ne_inverse a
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

theorem labelledGirth_pow_bound (a : Parameters p) : a.q^4 ≤ 4*p^(labelledGirth a) := by
  obtain ⟨hn,w,hw⟩ := labelledGirth_spec a
  exact reducedWord_length_bound a hn w hw

theorem labelledGirth_lower_bound (a : Parameters p) :
    (4 * Real.log (a.q : ℝ) - Real.log 4) / Real.log (p : ℝ) ≤ (labelledGirth a : ℝ) :=
  log_bound_of_four_mul_pow a.degreePrime.one_lt a.prime.pos (labelledGirth_pow_bound a)

theorem labelledGirth_le_simpleGirth (a : Parameters p) : labelledGirth a ≤ (simpleGraph a).girth := by
  obtain ⟨u,w,hw,he⟩ := SimpleGraph.exists_girth_eq_length.mpr (simpleGraph_not_isAcyclic a)
  rw [he]
  exact labelledGirth_min a ⟨by have h := hw.three_le_length; omega,
    trailReducedWord a w hw.isTrail,wordPGL_closedWalk a w⟩

end IntervalsTuran.OriginalProof.Section2.GeneralPGL
