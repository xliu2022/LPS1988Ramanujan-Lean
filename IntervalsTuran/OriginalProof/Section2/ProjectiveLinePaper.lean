module
public import IntervalsTuran.OriginalProof.Section2.ProjectiveLineConclusions
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumPaper

/-! LPS Theorem 4.4 for the actual Schreier graphs: order, labelled degree,
connectivity, nonbipartiteness, and the spectrum on nonconstant eigenfunctions. -/
@[expose] public section
namespace IntervalsTuran.LPS1988
open OriginalProof.Section2

theorem projective_line_square {p : ℕ} (a : GeneralPSLAll.Parameters p) : squareLineConclusion a :=
  square_line_conclusion_of_rep a (GeneralPSLAll.representation_estimate a)

theorem projective_line_nonsquare {p : ℕ} (a : GeneralPGL.Parameters p) : nonsquareLineConclusion a :=
  nonsquare_line_conclusion_of_rep a (GeneralPGL.representation_estimate a)

end IntervalsTuran.LPS1988
