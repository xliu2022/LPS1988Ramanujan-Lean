module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumHecke
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPSL

@[expose] public section
noncomputable section
open scoped BigOperators MatrixGroups UpperHalfPlane ModularForm
namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS
open QEC.Coding.TannerLiftedProduct

/-- LPS (1.5), with the sharper uniform-in-k error O((k+1) p^(k/2)). -/
theorem representation_deviation_bound (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp4 : p%4=1) (hq4 : q%4=1) (hpq : p ≠ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |((PowerSeries.coeff (p^n) (lpsTraceThetaSeries q) : ℕ) : ℝ) -
        representationMainTerm p q n| ≤ C * (((n+1 : ℕ) : ℝ) * (Real.sqrt p)^n) := by
  letI : NeZero ((4*q)^2) := ⟨LPS.localCuspLevel_ne_zero q⟩
  apply representation_deviation_bound_of_hecke p q hp4 hq4 hpq
  have hp := (Fact.out : p.Prime).two_le
  exact weightTwoHeckeBound ((4*q)^2) p (by omega) _ ⟨q*(4*q),by ring⟩

/-- Theorem 4.1 for the concrete residue-branch graph at every degree prime,
under the size hypothesis in the project's LPSResiduePrime presentation. -/
theorem cayley_zeroSumBound {p : ℕ} (a : LPSResiduePrime p) :
    (cayley a).HasZeroSumBound (2*Real.sqrt p) := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact cayley_zeroSumBound_of_representation a
    (representation_deviation_bound p a.q a.degreeModFour a.modFour a.ne_degreePrime.symm)

theorem cayley_generates {p : ℕ} (a : LPSResiduePrime p) :
    Subgroup.closure ((cayley a).generators : Set (cayley a).Vertex) = ⊤ :=
  cayley_generates_of_spectral a (cayley_zeroSumBound a)

end IntervalsTuran.OriginalProof.Section2.GeneralLPS
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralLPS.representation_deviation_bound
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralLPS.cayley_zeroSumBound
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralLPS.cayley_generates
