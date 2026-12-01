module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumWeighted
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Generation from simplicity of the top eigenvalue of the labelled Cayley operator. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem eigenvalue_of_equation (a : ProjectiveQuotient p G) {μ : ℝ} (f : G → ℝ)
    (hn : f ≠ 0) (he : ∀ x, (∑ t : LPSGeneratorIndex p, f (x*a.label t)) = μ*f x) :
    Module.End.HasEigenvalue (adjacency a) μ := by
  let v : EuclideanSpace ℝ G := WithLp.toLp 2 f
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    ext x
    rw [adjacency_apply]
    exact he x
  · intro h
    apply hn
    exact congrArg WithLp.ofLp h

theorem closure_eq_top_of_multiplicity_one (a : ProjectiveQuotient p G)
    (hm : Module.finrank ℝ (Module.End.eigenspace (adjacency a) ((p:ℝ)+1)) = 1) :
    Subgroup.closure (Set.range a.label) = ⊤ := by
  classical
  let H := Subgroup.closure (Set.range a.label)
  let E := Module.End.eigenspace (adjacency a) ((p:ℝ)+1)
  have hinvariant (f : G → ℝ) (h : ∀ x t, f (x*a.label t) = f x) :
      WithLp.toLp 2 f ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext x
    rw [adjacency_apply]
    change (∑ t : LPSGeneratorIndex p, f (x*a.label t)) = ((p:ℝ)+1) * f x
    simp [h,generator_card a]
  let v : E := ⟨WithLp.toLp 2 (fun _ => (1:ℝ)),hinvariant _ (fun _ _ => rfl)⟩
  let w : E := ⟨WithLp.toLp 2 (fun x => if x ∈ H then (1:ℝ) else 0), hinvariant _ (by
    intro x t
    have ht : a.label t ∈ H := Subgroup.subset_closure (Set.mem_range_self t)
    simp [H.mul_mem_cancel_right ht])⟩
  have hn : v ≠ 0 := by
    intro h
    have he := congrArg (fun z : E => (z.1 : EuclideanSpace ℝ G) 1) h
    change (1:ℝ) = 0 at he
    exact one_ne_zero he
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v hn).mp hm w
  have hcv (x : G) := congrArg (fun z : E => (z.1 : EuclideanSpace ℝ G) x) hc
  have h1 := hcv 1
  change c * 1 = (if (1:G) ∈ H then (1:ℝ) else 0) at h1
  simp at h1
  apply top_unique
  intro x _
  change x ∈ H
  by_contra hx
  have h := hcv x
  change c * 1 = (if x ∈ H then (1:ℝ) else 0) at h
  simp [hx,h1] at h

end IntervalsTuran.OriginalProof.Section2.LabelledHecke
