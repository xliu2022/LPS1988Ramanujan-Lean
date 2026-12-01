/-
Spectral pullback for the projective-line quotient in LPS 1988, Theorem 4.4.
Each generator contributes separately, including at its fixed points.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SpectralEigenvalues
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators MatrixGroups LinearAlgebra.Projectivization
open IntervalsTuran.Spectral
namespace IntervalsTuran.LPS1988

/-- The adjacency operator on a group orbit, with the inverse convention
matching right multiplication in the project's Cayley operator. -/
def schreierAdj (G : FiniteCayley) {X : Type*} [MulAction G.Vertex X]
    (f : X → ℝ) (x : X) : ℝ :=
  ∑ s ∈ G.generators, f (s⁻¹ • x)

theorem adjacency_pullback (G : FiniteCayley) {X : Type*} [MulAction G.Vertex X]
    (x : X) (f : X → ℝ) (g : G.Vertex) :
    G.adjacency (fun h : G.Vertex => f (h⁻¹ • x)) g = schreierAdj G f (g⁻¹ • x) := by
  simp only [FiniteCayley.adjacency, schreierAdj, mul_inv_rev, mul_smul]

/-- All nonconstant eigenfunctions on a transitive orbit inherit the normalized
zero-sum bound of the Cayley graph. This includes any exceptional negative
eigenvalue if one exists. -/
theorem schreier_nonconstant_eigenvalue_bound (G : FiniteCayley)
    {X : Type*} [MulAction G.Vertex X] [MulAction.IsPretransitive G.Vertex X]
    {θ μ : ℝ} (hbound : G.HasZeroSumBound θ) (f : X → ℝ)
    (hn : ∃ x y, f x ≠ f y) (he : ∀ x, schreierAdj G f x = μ * f x) : |μ| ≤ θ := by
  classical
  obtain ⟨x, y, hxy⟩ := hn
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G.Vertex x y
  let F (h : G.Vertex) := f (h⁻¹ • x)
  have heF (h : G.Vertex) : G.adjacency F h = μ * F h :=
    (adjacency_pullback G x f h).trans (he _)
  have hmean : μ * G.mean F = G.valency * G.mean F := by
    have hh := G.sum_adjacency F
    simp_rw [heF] at hh
    rw [← Finset.mul_sum] at hh
    unfold FiniteCayley.mean
    simpa only [mul_div_assoc] using congrArg (fun a : ℝ => a / G.order) hh
  have hnon : G.centered F ≠ 0 := by
    intro hz
    have hx := congrFun hz 1
    have hy := congrFun hz g⁻¹
    simp [FiniteCayley.centered, F] at hx
    simp [FiniteCayley.centered, F, hg] at hy
    exact hxy (by linarith)
  apply G.hasZeroSumEigenvalueBound_of_bound hbound μ (G.centered F) (G.sum_centered F) hnon
  funext h
  rw [G.adjacency_centered, heF, ← hmean]
  unfold FiniteCayley.centered
  ring

/-- In the square branch the quotient vertices are the actual projective lines
over the finite field. The input is the Cayley spectral estimate. -/
theorem psl_projective_line_bound {q : ℕ} [Fact q.Prime]
    (S : Finset PSL(2, ZMod q)) (h1 : 1 ∉ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S)
    {θ μ : ℝ} (f : ℙ (ZMod q) (Fin 2 → ZMod q) → ℝ)
    (hn : ∃ x y, f x ≠ f y)
    (he : ∀ x, (∑ s ∈ S, f (s⁻¹ • x)) = μ * f x)
    (hb : (⟨PSL(2, ZMod q), S, h1, hi⟩ : FiniteCayley).HasZeroSumBound θ) :
    |μ| ≤ θ := by
  let G : FiniteCayley := ⟨PSL(2, ZMod q), S, h1, hi⟩
  apply @schreier_nonconstant_eigenvalue_bound G _ (inferInstanceAs
    (MulAction PSL(2, ZMod q) _)) (inferInstanceAs (MulAction.IsPretransitive PSL(2, ZMod q) _))
    θ μ hb f hn
  intro x
  simpa [schreierAdj, G] using he x

end IntervalsTuran.LPS1988
