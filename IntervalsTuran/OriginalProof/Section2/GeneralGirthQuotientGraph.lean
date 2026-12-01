/- The quotient of the arithmetic tree is the finite LPS Cayley graph. -/
module
public import IntervalsTuran.OriginalProof.Section2.QuaternionQuotientGraph
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumLambdaQuotient

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
open QuaternionCongruence
variable {p : ℕ}

namespace GeneralPGL
/-- Generator-preserving graph isomorphism from the quotient of Λ(2) to the
PGL Cayley graph. -/
def lambdaGraphIso_of_representation (a : Parameters p) (hb : LabelledHecke.RepresentationEstimate p a.q) :
    quotientGraph a.degreePrime a.degreeModFour (lambdaCongruenceSubgroup a.degree_nonzero a.two_lt) ≃g
      simpleGraph a := by
  apply quotientGraphIso _ _ _ (simpleGraph a) (label a) (lambdaQuotientEquiv_of_representation a hb)
  · exact lambdaQuotientEquiv_generator a hb
  · intro x y
    constructor
    · intro h
      exact ⟨h.ne,(simpleGraph_adj_iff_exists_generator a x y).mp h⟩
    · intro h
      exact (simpleGraph_adj_iff_exists_generator a x y).mpr h.2
end GeneralPGL

namespace GeneralPSLAll
/-- Generator-preserving graph isomorphism from the quotient of Λ(2) to the
PSL Cayley graph, including when coincident labels give the same simple edge. -/
def lambdaGraphIso_of_representation (a : Parameters p) (hb : LabelledHecke.RepresentationEstimate p a.q) :
    quotientGraph a.degreePrime a.degreeModFour (lambdaCongruenceSubgroup a.degree_nonzero a.two_lt) ≃g
      simpleGraph a := by
  apply quotientGraphIso _ _ _ (simpleGraph a) (label a) (lambdaQuotientEquiv_of_representation a hb)
  · exact lambdaQuotientEquiv_generator a hb
  · intro x y
    rw [simpleGraph_adj_iff_exists_generator]
    constructor
    · rintro ⟨h,e⟩
      exact ⟨fun hxy => h (by simp [hxy]),e⟩
    · rintro ⟨h,e⟩
      exact ⟨fun he => h (inv_mul_eq_one.mp he),e⟩
end GeneralPSLAll

end IntervalsTuran.OriginalProof.Section2
