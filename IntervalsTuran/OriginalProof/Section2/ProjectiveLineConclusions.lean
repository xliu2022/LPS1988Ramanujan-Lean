module
public import IntervalsTuran.OriginalProof.Section2.LabelledOrbitGeometry


/-! LPS Theorem 4.4 for the actual Schreier graphs. -/
@[expose] public section
noncomputable section
open scoped MatrixGroups LinearAlgebra.Projectivization Classical

namespace IntervalsTuran.LPS1988
open OriginalProof.Section2 QEC.Coding.TannerLiftedProduct

def squareLineConclusion {p : ℕ} (a : GeneralPSLAll.Parameters p) : Prop :=
    Nat.card (ℙ (ZMod a.q) (Fin 2 → ZMod a.q)) = a.q+1 ∧
    LabelledRamanujan p (LPSGeneratorIndex p) (ℙ (ZMod a.q) (Fin 2 → ZMod a.q))
      (fun i x => (GeneralPSLAll.label a i)⁻¹ • x)

theorem square_line_conclusion_of_rep {p : ℕ} (a : GeneralPSLAll.Parameters p)
    (h : LabelledHecke.RepresentationEstimate p a.q) : squareLineConclusion a := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  refine ⟨card_projective_line a.q, labelledRamanujan_of_spectrum _ a.degreePrime
    (LabelledHecke.generator_card (GeneralPSLAll.quotient a)) ?_⟩
  intro μ f hn he
  exact projective_line_psl_of_representation a
    h f hn he

def nonsquareLineConclusion {p : ℕ} (a : GeneralPGL.Parameters p) : Prop :=
    Nat.card (ℙ (ZMod a.q) (Fin 2 → ZMod a.q)) = a.q+1 ∧
    LabelledRamanujan p (LPSGeneratorIndex p) (ℙ (ZMod a.q) (Fin 2 → ZMod a.q))
      (fun i x => (GeneralPGL.label a i)⁻¹ • x)

theorem nonsquare_line_conclusion_of_rep {p : ℕ} (a : GeneralPGL.Parameters p)
    (h : LabelledHecke.RepresentationEstimate p a.q) : nonsquareLineConclusion a := by
  letI : Fact p.Prime := ⟨a.degreePrime⟩
  refine ⟨card_projective_line a.q, labelledRamanujan_of_spectrum _ a.degreePrime
    (LabelledHecke.generator_card (GeneralPGL.quotient a)) ?_⟩
  intro μ f hn he
  exact projective_line_pgl_of_representation a
    h f hn he

end IntervalsTuran.LPS1988
