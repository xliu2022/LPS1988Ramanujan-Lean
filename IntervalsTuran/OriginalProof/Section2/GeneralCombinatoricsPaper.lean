/-
Copyright (c) 2026 Xizhi Liu. Released under Apache 2.0.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsLoopless
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsHoffman
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsOrdinarySpectrum
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrum

/-! # Section 5 for the two projective LPS graphs
The numerical assumptions refer only to the parameters of the graph.
The representation estimate is supplied by the general spectral theorem. -/
@[expose] public section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct

namespace GeneralPSLAll
variable {p : ℕ}

theorem sectionFive (a : Parameters p) (hsize : 2*p < a.q^2) :
    ((simpleGraph a).diam : ℝ) ≤ 2 * Real.log ((cayley a).order : ℝ) / Real.log p +
      2 * Real.log 2 / Real.log p + 1 ∧
    ((simpleGraph a).indepNum : ℝ) ≤ 2 * Real.sqrt p / (p+1) * Fintype.card PSL(2,ZMod a.q) ∧
    ((p : ℝ)+1) / (2 * Real.sqrt p) ≤ (simpleGraph a).chromaticNumber.toNat := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact sectionFive_of_representation a hsize (GeneralLPS.representation_deviation_bound p a.q
    a.degreeModFour a.modFour (quotient a).distinct)

/-- Original diameter bound on the entire square-determinant branch,
including coincident directions and stationary steps. -/
theorem support_diameter (a : Parameters p) :
    ((simpleGraph a).diam : ℝ) ≤ 2*Real.log (Fintype.card PSL(2,ZMod a.q)) / Real.log p +
      2*Real.log 2 / Real.log p + 1 := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact support_diameter_of_representation a (GeneralLPS.representation_deviation_bound p a.q
    a.degreeModFour a.modFour (quotient a).distinct)

/-- The independence estimate for any set avoiding all labelled edges,
including loops, at all paper moduli. -/
theorem labelled_independent (a : Parameters p) (s : Finset PSL(2,ZMod a.q))
    (hs : ∀ x ∈ s, ∀ t, x*label a t ∉ s) :
    (s.card:ℝ)*((p:ℝ)+1) ≤ 2*Real.sqrt p * Fintype.card PSL(2,ZMod a.q) := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact LabelledHecke.labelled_independent_card (quotient a) (controlled_of_representation a
    (GeneralLPS.representation_deviation_bound p a.q a.degreeModFour a.modFour (quotient a).distinct)) s hs

/-- Any proper finite coloring of the labelled graph satisfies the chromatic
bound, even when the quaternion labels coincide. -/
theorem labelled_coloring (a : Parameters p) {m : ℕ} (c : PSL(2,ZMod a.q) → Fin m)
    (hc : ∀ x t, c x ≠ c (x*label a t)) : ((p:ℝ)+1)/(2*Real.sqrt p) ≤ m := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact LabelledHecke.labelled_coloring_bound (quotient a) (controlled_of_representation a
    (GeneralLPS.representation_deviation_bound p a.q a.degreeModFour a.modFour (quotient a).distinct)) c hc

/-- Ordinary graph invariants only require the absence of loops, even
when distinct quaternion labels give the same graph edge. -/
theorem independent_and_chromatic (a : Parameters p) (hloop : ∀ t, label a t ≠ 1) :
    ((simpleGraph a).indepNum:ℝ) ≤ 2*Real.sqrt p / (p+1) * Fintype.card PSL(2,ZMod a.q) ∧
    ((p:ℝ)+1)/(2*Real.sqrt p) ≤ (simpleGraph a).chromaticNumber.toNat := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact independent_and_chromatic_of_loopless a hloop (GeneralLPS.representation_deviation_bound p a.q
    a.degreeModFour a.modFour (quotient a).distinct)

theorem independent_and_chromatic_of_size (a : Parameters p) (hsize : p < 4*a.q^2) :
    ((simpleGraph a).indepNum:ℝ) ≤ 2*Real.sqrt p / (p+1) * Fintype.card PSL(2,ZMod a.q) ∧
    ((p:ℝ)+1)/(2*Real.sqrt p) ≤ (simpleGraph a).chromaticNumber.toNat :=
  independent_and_chromatic a (label_ne_one a hsize)

theorem hoffman (a : Parameters p) (hsize : 2*p<a.q^2) :
    ((simpleGraph a).indepNum:ℝ) ≤ (2*Real.sqrt p) / ((p:ℝ)+1+2*Real.sqrt p) *
      Fintype.card PSL(2,ZMod a.q) := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact hoffman_of_representation a hsize (GeneralLPS.representation_deviation_bound p a.q
    a.degreeModFour a.modFour (quotient a).distinct)

end GeneralPSLAll

namespace GeneralPGL
variable {p : ℕ}

/-- The parity-corrected bipartite diameter bound. -/
theorem diameter_corrected (a : Parameters p) (hsize : 2*p < a.q^2) :
    ((simpleGraph a).diam : ℝ) ≤ 2 * Real.log ((cayley a).order : ℝ) / Real.log p + 2 := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact diameter_of_representation a hsize (GeneralLPS.representation_deviation_bound p a.q
    a.degreeModFour a.modFour (quotient a).distinct)

/-- The corrected diameter bound with no injectivity condition on labels. -/
theorem support_diameter (a : Parameters p) :
    ((simpleGraph a).diam : ℝ) ≤ 2*Real.log (Fintype.card PGL(2,ZMod a.q)) / Real.log p + 2 := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact support_diameter_of_representation a (GeneralLPS.representation_deviation_bound p a.q
    a.degreeModFour a.modFour (quotient a).distinct)

/-- The original numerical constant on the entire part of the bipartite
branch where the interval [n²,4n²] contains a power of p. -/
theorem printed_diameter_of_power_in_interval (a : Parameters p) (m : ℕ)
    (hl : (Fintype.card PGL(2,ZMod a.q))^2 ≤ p^m)
    (hu : p^m ≤ (2*Fintype.card PGL(2,ZMod a.q))^2) :
    ((simpleGraph a).diam : ℝ) ≤ 2*Real.log (Fintype.card PGL(2,ZMod a.q)) / Real.log p +
      2*Real.log 2 / Real.log p + 1 := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact LabelledHecke.rounded_diameter a.degreePrime.one_lt Fintype.card_pos hl hu
    (support_diameter_strict_of_representation a (GeneralLPS.representation_deviation_bound p a.q
      a.degreeModFour a.modFour (quotient a).distinct))

end GeneralPGL

end IntervalsTuran.OriginalProof.Section2
