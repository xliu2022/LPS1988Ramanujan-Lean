module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumQuaternionImage

/-! Connectivity after forgetting labels and erasing loops, for all prime pairs. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2
variable {p : ℕ}

theorem connected_of_label_generators {G I : Type*} [Group G] (Y : SimpleGraph G)
    (s : I → G) (hgen : Subgroup.closure (Set.range s)=⊤)
    (h : ∀ x i, Y.Reachable x (x*s i)) : Y.Connected := by
  have hreach (z : G) (hz : z ∈ Subgroup.closure (Set.range s)) :
      ∀ x, Y.Reachable x (x*z) := by
    induction hz using Subgroup.closure_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; exact fun x => h x i
    | one => intro x; simp
    | mul x y _ _ hx hy =>
      intro v
      simpa [mul_assoc] using (hx v).trans (hy (v*x))
    | inv x _ hx =>
      intro v
      simpa [mul_assoc] using (hx (v*x⁻¹)).symm
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨1,fun z => by simpa using hreach z (hgen ▸ Subgroup.mem_top z) 1⟩

theorem GeneralPGL.simpleGraph_connected_of_representation (a : GeneralPGL.Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) : (GeneralPGL.simpleGraph a).Connected := by
  apply connected_of_label_generators _ _ (GeneralPGL.weighted_generates_of_representation a hb)
  intro x t
  apply SimpleGraph.Adj.reachable
  apply (GeneralPGL.simpleGraph_adj_iff_exists_generator a _ _).mpr
  exact ⟨t,by simp⟩

theorem GeneralPSLAll.simpleGraph_connected_of_representation (a : GeneralPSLAll.Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) : (GeneralPSLAll.simpleGraph a).Connected := by
  apply connected_of_label_generators _ _ (GeneralPSLAll.weighted_generates_of_representation a hb)
  intro x t
  by_cases ht : GeneralPSLAll.label a t = 1
  · simp [ht]
  apply SimpleGraph.Adj.reachable
  apply (GeneralPSLAll.simpleGraph_adj_iff_exists_generator a _ _).mpr
  simpa using And.intro ht (show ∃ u, GeneralPSLAll.label a u = GeneralPSLAll.label a t from ⟨t,rfl⟩)

end IntervalsTuran.OriginalProof.Section2
