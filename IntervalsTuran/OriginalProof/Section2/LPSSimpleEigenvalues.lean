module
public import IntervalsTuran.OriginalProof.Section2.AlonBoppana
public import IntervalsTuran.OriginalProof.Section2.GeneralCombinatoricsProjective
/-! Ordinary simple-graph adjacency spectra at injective parameters. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators Classical Matrix
set_option backward.isDefEq.respectTransparency false
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2
private theorem adjacency_real_eigenpair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∃ f : V → ℝ, f ≠ 0 ∧ ∀ x, (G.adjMatrix ℝ *ᵥ f) x = adjacencyEigenvalues G i * f x := by
  let h := adjacency_hermitian G
  refine ⟨fun x => h.eigenvectorBasis i x, ?_,fun x => congrFun (h.mulVec_eigenvectorBasis i) x⟩
  intro hz
  apply h.eigenvectorBasis.orthonormal.ne_zero i
  ext x
  exact congrFun hz x

theorem psl_simple_eigenvalues_of_representation {p : ℕ} (a : GeneralPSLAll.Parameters p)
    (hsize : 2*p < a.q^2) (hr : LabelledHecke.RepresentationEstimate p a.q) (i : PSL(2,ZMod a.q))
    (htop : adjacencyEigenvalues (GeneralPSLAll.simpleGraph a) i ≠ (p:ℝ)+1) :
    |adjacencyEigenvalues (GeneralPSLAll.simpleGraph a) i| ≤ 2*Real.sqrt p := by
  obtain ⟨f,hf,he⟩ := adjacency_real_eigenpair (GeneralPSLAll.simpleGraph a) i
  apply (GeneralPSLAll.weighted_spectrum_of_representation a hr).1 _ _ htop
  apply GeneralPSLAll.weighted_eigenvalue a f hf
  intro x
  rw [← GeneralPSLAll.simpleAdjacency_eq_sum a hsize]
  exact ((GeneralPSLAll.cayley a).simpleGraph_adjMatrix_mulVec f x).symm.trans (he x)

theorem pgl_simple_eigenvalues_of_representation {p : ℕ} (a : GeneralPGL.Parameters p)
    (hsize : 2*p < a.q^2) (hr : LabelledHecke.RepresentationEstimate p a.q) (i : PGL(2,ZMod a.q))
    (htop : adjacencyEigenvalues (GeneralPGL.simpleGraph a) i ≠ (p:ℝ)+1)
    (hbot : adjacencyEigenvalues (GeneralPGL.simpleGraph a) i ≠ -((p:ℝ)+1)) :
    |adjacencyEigenvalues (GeneralPGL.simpleGraph a) i| ≤ 2*Real.sqrt p := by
  obtain ⟨f,hf,he⟩ := adjacency_real_eigenpair (GeneralPGL.simpleGraph a) i
  apply (GeneralPGL.weighted_spectrum_of_representation a hr).1 _ _ htop hbot
  apply GeneralPGL.weighted_eigenvalue a f hf
  intro x
  rw [← GeneralPGL.simpleAdjacency_eq_sum a hsize]
  exact ((GeneralPGL.cayley a).simpleGraph_adjMatrix_mulVec f x).symm.trans (he x)
end IntervalsTuran.LPS1988
