/-
The stabilizer argument for the quotient graph on the projective line.
The group convolution and orbit operator both count labelled edges with multiplicity.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLBipartite
public import IntervalsTuran.OriginalProof.Section2.SchreierSpectrum

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix MatrixGroups LinearAlgebra.Projectivization
namespace IntervalsTuran.LPS1988

def orbitAdj {H X I : Type*} [Group H] [MulAction H X] [Fintype I] (s : I → H)
    (f : X → ℝ) (x : X) : ℝ := ∑ i, f ((s i)⁻¹ • x)

/-- If the bottom eigenspace of the Cayley graph is the sign character, an
odd element in a point stabilizer rules out that eigenvalue on the quotient. -/
theorem orbit_no_negative_sign {H X I : Type*} [Group H] [MulAction H X]
    [MulAction.IsPretransitive H X] [Fintype I] (s : I → H) (χ : H →* ℝ)
    (x₀ : X) (hfix : ∃ h : H, h • x₀ = x₀ ∧ χ h = -1)
    (d : ℝ) (hbottom : ∀ F : H → ℝ,
      (∀ g, ∑ i, F (g*s i) = -d*F g) → ∃ c : ℝ, ∀ g, F g = c*χ g)
    (f : X → ℝ) (he : ∀ x, orbitAdj s f x = -d*f x) : f = 0 := by
  let F (g : H) := f (g⁻¹ • x₀)
  have hF (g : H) : ∑ i, F (g*s i) = -d*F g := by
    simpa only [F, orbitAdj, mul_inv_rev, mul_smul] using he (g⁻¹ • x₀)
  obtain ⟨c, hc⟩ := hbottom F hF
  obtain ⟨h, hh, hsign⟩ := hfix
  have h1 := hc 1
  have h2 := hc h
  have hinv : h⁻¹ • x₀ = x₀ := by rw [inv_smul_eq_iff, hh]
  simp only [F, inv_one, one_smul, map_one, mul_one] at h1
  simp only [F, hinv, hsign, mul_neg_one] at h2
  have hc0 : c=0 := by linarith
  funext x
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq H x₀ x
  simpa [F,hc0,hg] using hc g⁻¹

/-- Any nonzero eigenfunction lifts at a base point where it is nonzero. -/
theorem orbit_eigenfunction_lift {H X I : Type*} [Group H] [MulAction H X]
    [Fintype I] (s : I → H) {μ : ℝ} (f : X → ℝ) (hn : f ≠ 0)
    (he : ∀ x, orbitAdj s f x = μ*f x) :
    ∃ F : H → ℝ, F ≠ 0 ∧ ∀ g, ∑ i, F (g*s i) = μ*F g := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by simpa [funext_iff] using hn
  let F (g : H) := f (g⁻¹ • x)
  refine ⟨F, fun hz => hx (by simpa [F] using congrFun hz 1), ?_⟩
  intro g
  simpa only [F, orbitAdj, mul_inv_rev, mul_smul] using he (g⁻¹ • x)

local notation "line" q => ℙ (ZMod q) (Fin 2 → ZMod q)
open OriginalProof.Section2.GeneralPGL

/-- SL already acts transitively on the line, hence so does PGL. -/
theorem pgl_transitive (q : ℕ) [Fact q.Prime] :
    MulAction.IsPretransitive PGL(2, ZMod q) (line q) := by
  constructor
  intro x y
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq SL(2, ZMod q) x y
  refine ⟨Matrix.SpecialLinearGroup.toPGL g, ?_⟩
  convert hg using 1
  induction x using Projectivization.ind with
  | h v h => rfl

/-- An explicit diagonal element with determinant p fixes the second
coordinate line. In the nonsquare branch its determinant character is -1. -/
theorem exists_odd_stabilizer {p : ℕ} (a : Parameters p) :
    ∃ (x : line a.q) (h : PGL(2, ZMod a.q)),
      h • x = x ∧ determinantCharacter a.q h = -1 := by
  let F := ZMod a.q
  let u : Fˣ := Units.mk0 (p : ZMod a.q) a.degree_nonzero
  let g : GL (Fin 2) F :=
    ⟨Matrix.diagonal ![(u : F), 1], Matrix.diagonal ![((u⁻¹ : Fˣ) : F), 1], by
       rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
       funext i; fin_cases i <;> simp,
     by
       rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
       funext i; fin_cases i <;> simp⟩
  let v : Fin 2 → F := ![0,1]
  have hv : v ≠ 0 := by intro h; have := congrFun h 1; simp [v] at this
  refine ⟨Projectivization.mk F v hv, Matrix.ProjGenLinGroup.mk g, ?_, ?_⟩
  · rw [Projectivization.PGL.mk_smul_mk]
    have heq : g • v = v := by
      change (Matrix.diagonal ![(u:F),1]) *ᵥ v = v
      funext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal, v]
    congr 1
  · change quadraticChar (ZMod a.q) ((Matrix.diagonal ![(u : F), 1]).det) = -1
    have hdet : (Matrix.diagonal ![(u : F),1]).det = (p : ZMod a.q) := by
      simp [u, F]
    rw [hdet]
    have h := a.nonresidue
    change quadraticChar (ZMod a.q) ((p : ℤ) : ZMod a.q) = -1 at h
    simpa only [Int.cast_natCast] using h

end IntervalsTuran.LPS1988
