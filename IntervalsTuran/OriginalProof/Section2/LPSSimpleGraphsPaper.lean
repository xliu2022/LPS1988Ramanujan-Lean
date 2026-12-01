module
public import IntervalsTuran.OriginalProof.Section2.LPSSimpleEigenvalues
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaperGroups

/-! LPS Theorem 4.1 for ordinary finite simple graphs and the actual adjacency matrix. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups Classical
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2

theorem ramanujan_simple_psl {p : ℕ} (a : GeneralPSLAll.Parameters p) (hsize : 2*p < a.q^2) :
    (GeneralPSLAll.simpleGraph a).Connected ∧ (GeneralPSLAll.simpleGraph a).IsRegularOfDegree (p+1) ∧
    ¬ (GeneralPSLAll.simpleGraph a).IsBipartite ∧ ∀ i : PSL(2,ZMod a.q),
    adjacencyEigenvalues (GeneralPSLAll.simpleGraph a) i ≠ (p:ℝ)+1 →
      |adjacencyEigenvalues (GeneralPSLAll.simpleGraph a) i| ≤ 2*Real.sqrt p := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact ⟨GeneralPSLAll.simpleGraph_connected a, GeneralPSLAll.simpleGraph_isRegular a hsize,
    GeneralPSLAll.not_bipartite a, psl_simple_eigenvalues_of_representation a hsize
      (GeneralLPS.representation_deviation_bound p a.q a.degreeModFour a.modFour (GeneralPSLAll.quotient a).distinct)⟩

theorem ramanujan_simple_pgl {p : ℕ} (a : GeneralPGL.Parameters p) (hsize : 2*p < a.q^2) :
    (GeneralPGL.simpleGraph a).Connected ∧ (GeneralPGL.simpleGraph a).IsRegularOfDegree (p+1) ∧
    (GeneralPGL.simpleGraph a).IsBipartite ∧ ∀ i : PGL(2,ZMod a.q),
    adjacencyEigenvalues (GeneralPGL.simpleGraph a) i ≠ (p:ℝ)+1 →
    adjacencyEigenvalues (GeneralPGL.simpleGraph a) i ≠ -((p:ℝ)+1) →
      |adjacencyEigenvalues (GeneralPGL.simpleGraph a) i| ≤ 2*Real.sqrt p := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  exact ⟨GeneralPGL.simpleGraph_connected a, GeneralPGL.simpleGraph_isRegular a hsize,
    GeneralPGL.simpleGraph_bipartite a, pgl_simple_eigenvalues_of_representation a hsize
      (GeneralLPS.representation_deviation_bound p a.q a.degreeModFour a.modFour (GeneralPGL.quotient a).distinct)⟩
end IntervalsTuran.LPS1988
