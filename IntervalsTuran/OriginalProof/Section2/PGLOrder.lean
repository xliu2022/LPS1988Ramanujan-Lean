module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace IntervalsTuran.LPS1988

/-- The order in the nonsquare branch, including characteristic two. -/
theorem card_pgl_two_zmod (q : ℕ) [Fact q.Prime] :
    Nat.card PGL(Fin 2, ZMod q) = q * (q^2 - 1) := by
  classical
  let f : (ZMod q)ˣ →* GL (Fin 2) (ZMod q) := Matrix.GeneralLinearGroup.scalar (Fin 2)
  have hinj : Function.Injective f := by
    intro u v h
    apply Units.ext
    have hh := congrArg (fun A : GL (Fin 2) (ZMod q) =>
      (A.val : Matrix (Fin 2) (Fin 2) (ZMod q)) 0 0) h
    simpa [f, Matrix.GeneralLinearGroup.scalar] using hh
  have hc : Nat.card (Subgroup.center (GL (Fin 2) (ZMod q))) = q - 1 := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    change Nat.card f.range = q - 1
    rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_units]
    simp
  have hg := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (GL (Fin 2) (ZMod q)))
  rw [hc, Matrix.card_GL_field (n := 2)] at hg
  simp only [ZMod.card, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at hg
  change _ = Nat.card PGL(Fin 2, ZMod q) * (q - 1) at hg
  have hdiff : q^2 - q = q * (q-1) := by rw [Nat.mul_sub_left_distrib, pow_two, mul_one]
  rw [hdiff] at hg
  have hpos := (Fact.out : q.Prime).two_le
  apply Nat.mul_right_cancel (m := q-1) (by omega)
  rw [← hg]
  ac_rfl

/-- The projective line in Theorem 4.4 has q+1 points. -/
theorem card_projective_line (q : ℕ) [Fact q.Prime] :
    Nat.card (ℙ (ZMod q) (Fin 2 → ZMod q)) = q+1 := by
  simpa using (Projectivization.card_of_finrank_two (ZMod q) (Fin 2 → ZMod q) (by simp))

/-- For p=61, q=5 the PSL order in the paper is 60 while the labelled
degree is 62. In the simple graph convention these parameters cannot have
that degree. The labelled adjacency operator retains multiplicities. -/
theorem simple_graph_obstruction_61_5 (G : SimpleGraph (Fin 60)) [DecidableRel G.Adj] :
    ¬ G.IsRegularOfDegree (61+1) := by
  intro h
  have b := G.degree_lt_card_verts (0 : Fin 60)
  rw [h.degree_eq, Fintype.card_fin] at b
  omega

end IntervalsTuran.LPS1988
