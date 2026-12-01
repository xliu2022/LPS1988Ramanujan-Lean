module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumQuotients
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumArithmetic

/-! The polynomial spectral identity (4.15), and the two branches of the
Eisenstein main term in (4.19) and (4.20). -/
@[expose] public section
noncomputable section
open scoped MatrixGroups BigOperators Classical
namespace IntervalsTuran.OriginalProof.Section2
open QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

theorem LabelledHecke.spectral_sum_eq_representation {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : LabelledHecke.ProjectiveQuotient p G) (k : ℕ) :
    (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ G)),
      (Hecke.polynomial p k).eval ((LabelledHecke.adjacency_symmetric a).eigenvalues rfl i)) =
      (Fintype.card G:ℝ)/2 * ((lpsTraceQuadraticShell a.q (p^k)).card : ℝ) := by
  rw [← Hecke.trace_polynomial_eq_sum,LabelledHecke.trace_hecke_eq_theta,coeff_lpsTraceThetaSeries]

namespace GeneralPSLAll

theorem representation_main_term (a : Parameters p) (k : ℕ) :
    GeneralLPS.representationMainTerm p a.q k =
      2 * (∑ i ∈ Finset.range (k+1), (p:ℝ)^i) /
        (Fintype.card PSL(2,ZMod a.q):ℝ) := by
  have hs := (legendreSym.eq_one_iff' a.q a.degree_nonzero).mp a.residue
  have hk : IsSquare ((p^k:ℕ):ZMod a.q) := by rw [Nat.cast_pow]; exact hs.pow _
  rw [GeneralLPS.representationMainTerm,if_pos hk,← weighted_group_order a]
  ring

end GeneralPSLAll
namespace GeneralPGL

theorem power_is_square_iff_even (a : Parameters p) (k : ℕ) :
    IsSquare ((p^k:ℕ):ZMod a.q) ↔ Even k := by
  constructor
  · intro hs
    by_contra he
    have hleg : legendreSym a.q (p^k:ℕ) = 1 := (legendreSym.eq_one_iff' a.q
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ a.degree_nonzero)).mpr hs
    have hchi : quadraticChar (ZMod a.q) (p:ZMod a.q) = -1 := by
      simpa [legendreSym] using a.nonresidue
    simp [legendreSym,map_pow,hchi,(Nat.not_even_iff_odd.mp he).neg_one_pow] at hleg
  · intro h
    rw [Nat.cast_pow]
    exact h.isSquare_pow _

theorem representation_main_term (a : Parameters p) (k : ℕ) :
    GeneralLPS.representationMainTerm p a.q k = if Even k then
      4 * (∑ i ∈ Finset.range (k+1), (p:ℝ)^i) /
        (Fintype.card PGL(2,ZMod a.q):ℝ) else 0 := by
  simp only [GeneralLPS.representationMainTerm,power_is_square_iff_even,weighted_group_order]

theorem odd_representation_number (a : Parameters p) (k : ℕ) (hk : Odd k) :
    (lpsTraceQuadraticShell a.q (p^k)).card = 0 := by
  rw [← coeff_lpsTraceThetaSeries]
  exact GeneralLPS.theta_coeff_eq_zero_of_nonsquare _ _
    (fun h => (Nat.not_even_iff_odd.mpr hk) ((power_is_square_iff_even a k).mp h))

end GeneralPGL
end IntervalsTuran.OriginalProof.Section2
#print axioms IntervalsTuran.OriginalProof.Section2.LabelledHecke.spectral_sum_eq_representation
