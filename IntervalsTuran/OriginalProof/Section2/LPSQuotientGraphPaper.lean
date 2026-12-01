/- The group-quotient identification of §3 as an isomorphism of the actual graphs. -/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthQuotientGraph
public import IntervalsTuran.OriginalProof.Section2.QuaternionQuotientDistance
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaperGroups

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
open QuaternionCongruence
variable {p : ℕ}

def GeneralPGL.lambdaGraphIso (a : GeneralPGL.Parameters p) :
    quotientGraph a.degreePrime a.degreeModFour (lambdaCongruenceSubgroup a.degree_nonzero a.two_lt) ≃g
      GeneralPGL.simpleGraph a :=
  GeneralPGL.lambdaGraphIso_of_representation a (GeneralPGL.representation_estimate a)

def GeneralPSLAll.lambdaGraphIso (a : GeneralPSLAll.Parameters p) :
    quotientGraph a.degreePrime a.degreeModFour (lambdaCongruenceSubgroup a.degree_nonzero a.two_lt) ≃g
      GeneralPSLAll.simpleGraph a :=
  GeneralPSLAll.lambdaGraphIso_of_representation a (GeneralPSLAll.representation_estimate a)

theorem GeneralPGL.diameter_tree_formula (a : GeneralPGL.Parameters p) :
    (GeneralPGL.simpleGraph a).diam =
      sSup (Set.range (fun uv : Lambda p × Lambda p =>
        sInf (Set.range (fun γ : lambdaCongruenceSubgroup a.degree_nonzero a.two_lt =>
          (lambdaGraph a.degreePrime a.degreeModFour).dist uv.1 (γ.val*uv.2))))) :=
  concrete_diameter_eq_orbit_sup_inf _ _ _ _ (GeneralPGL.lambdaGraphIso a)

theorem GeneralPSLAll.diameter_tree_formula (a : GeneralPSLAll.Parameters p) :
    (GeneralPSLAll.simpleGraph a).diam =
      sSup (Set.range (fun uv : Lambda p × Lambda p =>
        sInf (Set.range (fun γ : lambdaCongruenceSubgroup a.degree_nonzero a.two_lt =>
          (lambdaGraph a.degreePrime a.degreeModFour).dist uv.1 (γ.val*uv.2))))) :=
  concrete_diameter_eq_orbit_sup_inf _ _ _ _ (GeneralPSLAll.lambdaGraphIso a)

end IntervalsTuran.OriginalProof.Section2
