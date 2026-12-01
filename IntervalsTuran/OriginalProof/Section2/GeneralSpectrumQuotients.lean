module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumGeneration
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPGLBipartite
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLReduction
public import IntervalsTuran.OriginalProof.Section2.PGLOrder
public import IntervalsTuran.Spectral.SmoothOrders

/-! Concrete square- and nonsquare-determinant quotients of the labelled quaternion graph. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators Classical
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct

namespace GeneralPSLAll
variable {p : ℕ}

def quotient (a : Parameters p) : LabelledHecke.ProjectiveQuotient p PSL(2,ZMod a.q) where
  degreePrime := a.degreePrime
  degreeModFour := a.degreeModFour
  label := label a
  conjugate := label_conj a
  q := a.q
  prime := a.prime
  modFour := a.modFour
  distinct := by
    intro h
    exact a.degree_nonzero ((congrArg (fun x : ℕ => (x : ZMod a.q)) h).trans (ZMod.natCast_self a.q))
  scalar_criterion := wordProduct_eq_one_iff a

abbrev weightedAdjacency (a : Parameters p) := LabelledHecke.adjacency (quotient a)

theorem weighted_eigenvalue (a : Parameters p) {μ : ℝ} (f : PSL(2,ZMod a.q) → ℝ)
    (hn : f ≠ 0) (he : ∀ x, (∑ t : LPSGeneratorIndex p, f (x * label a t)) = μ*f x) :
    Module.End.HasEigenvalue (weightedAdjacency a) μ :=
  LabelledHecke.eigenvalue_of_equation (quotient a) f hn he

theorem weighted_group_order (a : Parameters p) :
    2 * (Fintype.card PSL(2,ZMod a.q):ℝ) = (a.q:ℝ)*((a.q:ℝ)^2-1) := by
  have hcard : Fintype.card PSL(2,ZMod a.q) = IntervalsTuran.Spectral.pslOrder a.q := by
    rw [IntervalsTuran.Spectral.pslOrder_eq_standard]
    trans @Fintype.card PSL(2,ZMod a.q) (QuotientGroup.fintype (Subgroup.center SL(2,ZMod a.q)))
    · exact @Fintype.card_congr _ _ _ (QuotientGroup.fintype (Subgroup.center SL(2,ZMod a.q))) (Equiv.refl _)
    · exact card_psl_two_zmod a.q (ne_of_gt a.two_lt)
  rw [hcard, IntervalsTuran.Spectral.pslOrder_cast]
  ring

end GeneralPSLAll

namespace GeneralPGL
variable {p : ℕ}

def quotient (a : Parameters p) : LabelledHecke.ProjectiveQuotient p PGL(2,ZMod a.q) where
  degreePrime := a.degreePrime
  degreeModFour := a.degreeModFour
  label := label a
  conjugate := label_conj a
  q := a.q
  prime := a.prime
  modFour := a.modFour
  distinct := by
    intro h
    exact a.degree_nonzero ((congrArg (fun x : ℕ => (x : ZMod a.q)) h).trans (ZMod.natCast_self a.q))
  scalar_criterion := wordProduct_eq_one_iff a

abbrev weightedAdjacency (a : Parameters p) := LabelledHecke.adjacency (quotient a)

theorem weighted_eigenvalue (a : Parameters p) {μ : ℝ} (f : PGL(2,ZMod a.q) → ℝ)
    (hn : f ≠ 0) (he : ∀ x, (∑ t : LPSGeneratorIndex p, f (x * label a t)) = μ*f x) :
    Module.End.HasEigenvalue (weightedAdjacency a) μ :=
  LabelledHecke.eigenvalue_of_equation (quotient a) f hn he

def characterReal (a : Parameters p) : PGL(2,ZMod a.q) →* ℝ :=
  (Int.castRingHom ℝ).toMonoidHom.comp (determinantCharacter a.q)

@[simp] theorem characterReal_label (a : Parameters p) (t : LPSGeneratorIndex p) :
    characterReal a (label a t) = -1 := by
  change ((determinantCharacter a.q (label a t) : ℤ) : ℝ) = -1
  rw [determinantCharacter_label]
  norm_num

theorem weighted_group_order (a : Parameters p) :
    (Fintype.card PGL(2,ZMod a.q):ℝ) = (a.q:ℝ)*((a.q:ℝ)^2-1) := by
  rw [← Nat.card_eq_fintype_card, IntervalsTuran.LPS1988.card_pgl_two_zmod]
  have hp := a.prime.pos
  have hs : 1 ≤ a.q ^ 2 := Nat.one_le_pow 2 a.q hp
  push_cast [Nat.cast_sub hs]
  rfl

end GeneralPGL

end IntervalsTuran.OriginalProof.Section2
