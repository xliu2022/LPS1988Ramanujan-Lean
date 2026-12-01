/- The exact arithmetic double-coset model of the finite LPS graphs, pp. 263–264. -/
module
public import IntervalsTuran.OriginalProof.Section2.PadicDoubleCosetOrbit
public import IntervalsTuran.OriginalProof.Section2.LPSPadicTreeOrbit
public import IntervalsTuran.OriginalProof.Section2.QuaternionTreeOrbitQuotient
public import IntervalsTuran.OriginalProof.Section2.LPSQuotientGraphPaper

@[expose] public section
noncomputable section
open BruhatTits
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.LPS1988 QuaternionCongruence
variable {p : ℕ} [Fact p.Prime]

namespace QuaternionCongruence

/-- The true double-coset graph of the p-adic group, with the arithmetic image on the left. -/
def arithmeticDoubleCosetGraph (h4 : p%4=1) (N : Subgroup (Lambda p)) :=
  PadicTree.doubleCosetGraph p (N.map (lambdaPadic p h4))

/-- The tree orbit isomorphism descends to a graph isomorphism for every normal subgroup N. -/
def arithmeticDoubleCosetIso (h4 : p%4=1) (N : Subgroup (Lambda p)) [N.Normal] :
    arithmeticDoubleCosetGraph h4 N ≃g quotientGraph (Fact.out : p.Prime) h4 N :=
  (PadicTree.doubleCosetOrbitGraphIso p _).trans
    (lambdaOrbitQuotientIso (Fact.out : p.Prime) h4 _ (lambdaPadic p h4) N
      (lambdaPadicTreeIso h4) (fun g x => by simp [mul_smul])).symm

end QuaternionCongruence

/-- Nonsquare determinant class: the arithmetic double-coset graph is the given PGL Cayley graph. -/
def GeneralPGL.padicDoubleCosetIso (a : GeneralPGL.Parameters p) :
    arithmeticDoubleCosetGraph a.degreeModFour (lambdaCongruenceSubgroup a.degree_nonzero a.two_lt) ≃g
      GeneralPGL.simpleGraph a :=
  (arithmeticDoubleCosetIso a.degreeModFour _).trans (GeneralPGL.lambdaGraphIso a)

/-- Square determinant class: the arithmetic double-coset graph is the given PSL Cayley graph. -/
def GeneralPSLAll.padicDoubleCosetIso (a : GeneralPSLAll.Parameters p) :
    arithmeticDoubleCosetGraph a.degreeModFour (lambdaCongruenceSubgroup a.degree_nonzero a.two_lt) ≃g
      GeneralPSLAll.simpleGraph a :=
  (arithmeticDoubleCosetIso a.degreeModFour _).trans (GeneralPSLAll.lambdaGraphIso a)

end IntervalsTuran.OriginalProof.Section2
