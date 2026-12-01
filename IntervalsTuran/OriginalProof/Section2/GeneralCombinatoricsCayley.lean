/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatorics
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsDiameter
public import IntervalsTuran.OriginalProof.Section2.GeneralLPSCayleyGraph

@[expose] public section
open scoped MatrixGroups Matrix

namespace IntervalsTuran.Spectral.FiniteCayley

/-- Relate the graph-theoretic norm condition of Proposition 5.2 to the
project's generator sum. -/
theorem simpleGraph_zeroSumAdjacencyBound (G : FiniteCayley) {θ : ℝ}
    (h : G.HasZeroSumBound θ) : LPS1988.HasZeroSumAdjacencyBound G.simpleGraph θ := by
  intro f hf
  simpa only [G.simpleGraph_adjMatrix_mulVec, l2Norm] using h f hf

end IntervalsTuran.Spectral.FiniteCayley

namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS

open QEC.Coding.TannerLiftedProduct

/-- LPS (ii)(c,d) for arbitrary residue-branch parameters, given the
Ramanujan bound on the actual Cayley graph. -/
theorem indepNum_chromaticNumber_of_ramanujan {p : ℕ} (a : LPSResiduePrime p)
    (hspec : (cayley a).HasZeroSumBound (2 * Real.sqrt p)) :
    ((simpleGraph a).indepNum : ℝ) ≤ 2 * Real.sqrt p / (p+1) * Fintype.card PSL(2, ZMod a.q) ∧
      ((p : ℝ)+1) / (2 * Real.sqrt p) ≤ (simpleGraph a).chromaticNumber.toNat := by
  have hp : (0 : ℝ) < p := by exact_mod_cast a.degreePrime.pos
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
    LPS1988.independent_and_chromatic_bounds (simpleGraph a) (Nat.zero_lt_succ p)
      (simpleGraph_isRegular a) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hp))
      ((cayley a).simpleGraph_zeroSumAdjacencyBound hspec)

/-- LPS Theorem 5.1 on the actual residue-branch graph with arithmetic order. -/
theorem diameter_of_ramanujan {p : ℕ} (a : LPSResiduePrime p)
    (hspec : (cayley a).HasZeroSumBound (2 * Real.sqrt p)) :
    ((simpleGraph a).diam : ℝ) ≤ 2 * Real.log ((cayley a).order : ℝ) / Real.log p +
      2 * Real.log 2 / Real.log p + 1 :=
  LPS1988.diameter_of_zeroSum_ramanujan (cayley a) a.degreePrime.one_lt (cayley_valency a) hspec

end IntervalsTuran.OriginalProof.Section2.GeneralLPS
