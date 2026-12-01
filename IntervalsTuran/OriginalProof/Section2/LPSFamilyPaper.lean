module
public import IntervalsTuran.OriginalProof.Section2.LPSParameterWindow
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaper

@[expose] public section
open scoped MatrixGroups Classical
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll

/-- There are explicit LPS simple graphs of arbitrarily large girth and chromatic
number, and with arbitrarily small independence ratio. -/
theorem arbitrarily_large_girth_chromatic (g k : ℕ) : ∃ (p : ℕ) (a : Parameters p),
      (simpleGraph a).IsRegularOfDegree (p+1) ∧ g ≤ (simpleGraph a).girth ∧
      k ≤ (simpleGraph a).chromaticNumber.toNat ∧
      k * (simpleGraph a).indepNum ≤ Fintype.card PSL(2,ZMod a.q) := by
  apply large_girth_chromatic_of_representation _ g k
  intro p a
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact GeneralLPS.representation_deviation_bound p a.q a.degreeModFour a.modFour (quotient a).distinct

/-- The numerical conditions on the two primes suffice for the specific independence
exponent stated on p. 263. This is separate from existence of primes in that window. -/
theorem independence_exponent_of_parameters {p g : ℕ} (a : Parameters p)
    (hg : 0 < g) (hsize : 2*p < a.q^2) (hlength : p^(g-1) < 4*a.q^2)
    (horder : (Fintype.card PSL(2,ZMod a.q) : ℝ)^(1/(3*(g:ℝ))) ≤
      ((p:ℝ)+1)/(2*Real.sqrt p)) :
    g ≤ (simpleGraph a).girth ∧ ((simpleGraph a).indepNum : ℝ) ≤
      (Fintype.card PSL(2,ZMod a.q) : ℝ)^(1-1/(3*(g:ℝ))) := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact independence_exponent_of_representation a hg hsize hlength horder
    (GeneralLPS.representation_deviation_bound p a.q a.degreeModFour a.modFour (quotient a).distinct)

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
