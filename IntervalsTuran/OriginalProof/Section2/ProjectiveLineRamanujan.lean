module
public import IntervalsTuran.OriginalProof.Section2.ProjectiveOrbit
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumProjective

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups LinearAlgebra.Projectivization BigOperators Classical
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2 QEC.Coding.TannerLiftedProduct

private theorem orbit_top_constant {p : ℕ} {H : Type} [Group H] [Fintype H] [DecidableEq H]
    (a : LabelledHecke.ProjectiveQuotient p H)
    (hm : Module.finrank ℝ (Module.End.eigenspace (LabelledHecke.adjacency a) ((p:ℝ)+1)) = 1)
    {X : Type*} [MulAction H X] [MulAction.IsPretransitive H X] (f : X → ℝ)
    (he : ∀ x, orbitAdj a.label f x = ((p:ℝ)+1) * f x) (x y : X) : f x = f y := by
  let E := Module.End.eigenspace (LabelledHecke.adjacency a) ((p:ℝ)+1)
  have memE (v : H → ℝ) (hv : ∀ g, (∑ t, v (g*a.label t))=((p:ℝ)+1)*v g) :
      WithLp.toLp 2 v ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext g
    rw [LabelledHecke.adjacency_apply]
    exact hv g
  let oneE : E := ⟨WithLp.toLp 2 (fun _ : H => (1 : ℝ)), memE _ (by
    intro g; simp only [Finset.sum_const,Finset.card_univ,LabelledHecke.generator_card a,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one])⟩
  have hn : oneE ≠ 0 := by
    intro hz
    have h := congrArg (fun z : E => (z.1 : EuclideanSpace ℝ H) 1) hz
    exact one_ne_zero (α := ℝ) h
  let F (g : H) := f (g⁻¹ • x)
  have hF := memE F (by intro g; simpa [F, orbitAdj, mul_smul] using he (g⁻¹ • x))
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' oneE hn).mp hm ⟨_,hF⟩
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq H x y
  have h₁ := congrArg (fun z : E => (z.1 : EuclideanSpace ℝ H) 1) hc
  have h₂ := congrArg (fun z : E => (z.1 : EuclideanSpace ℝ H) g⁻¹) hc
  change c*1 = f ((1:H)⁻¹ • x) at h₁
  change c*1 = f ((g⁻¹)⁻¹ • x) at h₂
  simpa [hg] using h₁.symm.trans h₂

/-- The square-branch projective-line theorem, reduced to (1.5). -/
theorem projective_line_psl_of_representation {p : ℕ} (a : GeneralPSLAll.Parameters p)
    (h : LabelledHecke.RepresentationEstimate p a.q) {μ : ℝ}
    (f : ℙ (ZMod a.q) (Fin 2 → ZMod a.q) → ℝ) (hn : ∃ x y, f x ≠ f y)
    (he : ∀ x, orbitAdj (GeneralPSLAll.label a) f x = μ*f x) : |μ| ≤ 2*Real.sqrt p := by
  have hs := GeneralPSLAll.weighted_spectrum_of_representation a h
  obtain ⟨x,y,hxy⟩ := hn
  have hf : f ≠ 0 := by intro hh; simp [hh] at hxy
  obtain ⟨F,hF,hF'⟩ := orbit_eigenfunction_lift _ f hf he
  apply hs.1 μ (GeneralPSLAll.weighted_eigenvalue a F hF hF')
  rintro rfl
  exact hxy (orbit_top_constant (GeneralPSLAll.quotient a) hs.2 f he x y)

/-- The nonsquare-branch quotient loses the negative exceptional eigenvalue.
The diagonal element calculated above witnesses the obstruction in the stabilizer. -/
theorem projective_line_pgl_of_representation {p : ℕ} (a : GeneralPGL.Parameters p)
    (h : LabelledHecke.RepresentationEstimate p a.q) {μ : ℝ}
    (f : ℙ (ZMod a.q) (Fin 2 → ZMod a.q) → ℝ) (hn : ∃ x y, f x ≠ f y)
    (he : ∀ x, orbitAdj (GeneralPGL.label a) f x = μ*f x) : |μ| ≤ 2*Real.sqrt p := by
  haveI := pgl_transitive a.q
  have hs := GeneralPGL.weighted_spectrum_of_representation a h
  obtain ⟨x,y,hxy⟩ := hn
  have hf : f ≠ 0 := by intro hh; simp [hh] at hxy
  obtain ⟨F,hF,hF'⟩ := orbit_eigenfunction_lift _ f hf he
  apply hs.1 μ (GeneralPGL.weighted_eigenvalue a F hF hF')
  · rintro rfl
    exact hxy (orbit_top_constant (GeneralPGL.quotient a) hs.2.1 f he x y)
  · rintro rfl
    obtain ⟨z,g,hgz,hχ⟩ := exists_odd_stabilizer a
    apply hf
    apply orbit_no_negative_sign (GeneralPGL.label a) (GeneralPGL.characterReal a) z
      ⟨g,hgz,?_⟩ ((p:ℝ)+1) (GeneralPGL.negative_eigenfunction_of_multiplicity_one a hs.2.2) f he
    change ((GeneralPGL.determinantCharacter a.q g : ℤ) : ℝ) = -1
    exact_mod_cast hχ

end IntervalsTuran.LPS1988
