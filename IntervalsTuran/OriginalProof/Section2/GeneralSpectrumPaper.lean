module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumProjective
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrum
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumAsymptotic
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumFormulae

/-! The full LPS spectral theorem, with no size restriction on the distinct primes
in the paper's labelled Cayley construction. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators Classical Asymptotics
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct

namespace GeneralLPS

/-- The explicit epsilon-exponent asymptotic (1.5) for the representation number. -/
theorem representation_asymptotic (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp4 : p%4=1) (hq4 : q%4=1) (hpq : p ≠ q) (ε : ℝ) (hε : 0 < ε) :
    (fun k : ℕ => ((lpsTraceQuadraticShell q (p^k)).card : ℝ) -
      representationMainTerm p q k) =O[Filter.atTop]
    (fun k : ℕ => (p:ℝ)^((1/2+ε)*(k:ℝ))) :=
  representation_asymptotic_of_sharp_bound p q (representation_deviation_bound p q hp4 hq4 hpq) ε hε

end GeneralLPS

namespace GeneralPSLAll
variable {p : ℕ}

theorem representation_estimate (a : Parameters p) :
    LabelledHecke.RepresentationEstimate p a.q := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact GeneralLPS.representation_deviation_bound p a.q a.degreeModFour a.modFour (quotient a).distinct

/-- The Ramanujan bound and multiplicities for the actual PSL adjacency. -/
theorem weighted_spectrum (a : Parameters p) :
    (∀ μ : ℝ, Module.End.HasEigenvalue (weightedAdjacency a) μ → μ ≠ (p:ℝ)+1 →
      |μ| ≤ 2*Real.sqrt p) ∧
    Module.finrank ℝ (Module.End.eigenspace (weightedAdjacency a) ((p:ℝ)+1)) = 1 :=
  weighted_spectrum_of_representation a (representation_estimate a)

theorem weighted_generates (a : Parameters p) : Subgroup.closure (Set.range (label a)) = ⊤ :=
  weighted_generates_of_representation a (representation_estimate a)

end GeneralPSLAll

namespace GeneralPGL
variable {p : ℕ}

theorem representation_estimate (a : Parameters p) :
    LabelledHecke.RepresentationEstimate p a.q := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact GeneralLPS.representation_deviation_bound p a.q a.degreeModFour a.modFour (quotient a).distinct

/-- The Ramanujan bound and multiplicities for the actual PGL adjacency. -/
theorem weighted_spectrum (a : Parameters p) :
    (∀ μ : ℝ, Module.End.HasEigenvalue (weightedAdjacency a) μ → μ ≠ (p:ℝ)+1 →
      μ ≠ -((p:ℝ)+1) → |μ| ≤ 2*Real.sqrt p) ∧
    Module.finrank ℝ (Module.End.eigenspace (weightedAdjacency a) ((p:ℝ)+1)) = 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (weightedAdjacency a) (-((p:ℝ)+1))) = 1 :=
  weighted_spectrum_of_representation a (representation_estimate a)

theorem weighted_generates (a : Parameters p) : Subgroup.closure (Set.range (label a)) = ⊤ :=
  weighted_generates_of_representation a (representation_estimate a)

/-- Every bottom eigenfunction on PGL is a scalar multiple of the determinant character. -/
theorem negative_eigenfunction (a : Parameters p) (f : PGL(2,ZMod a.q) → ℝ)
    (he : ∀ x, (∑ t : LPSGeneratorIndex p, f (x*label a t)) = -((p:ℝ)+1)*f x) :
    ∃ c : ℝ, ∀ x, f x = c * characterReal a x :=
  negative_eigenfunction_of_multiplicity_one a (weighted_spectrum a).2.2 f he

end GeneralPGL

end IntervalsTuran.OriginalProof.Section2
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.weighted_spectrum
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPSLAll.weighted_generates
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.weighted_spectrum
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.weighted_generates
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralPGL.negative_eigenfunction
#print axioms IntervalsTuran.OriginalProof.Section2.GeneralLPS.representation_asymptotic
