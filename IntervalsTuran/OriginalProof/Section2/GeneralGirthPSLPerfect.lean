/- Natural-number girth of the (loop-erased) PSL Cayley graph, including
the range where distinct integral directions give the same edge. -/
module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumNonbipartite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
variable {p : ℕ}

theorem simpleGraph_girth_lower_bound_all_of_representation (a : Parameters p)
    (hb : LabelledHecke.RepresentationEstimate p a.q) :
    2*Real.log (a.q:ℝ)/Real.log (p:ℝ) ≤ ((simpleGraph a).girth:ℝ) := by
  apply GeneralLPS.log_length_bound_of_four_mul_sq_le_pow a.degreePrime.one_lt a.prime.pos
  apply girth_pow_of_not_acyclic
  exact fun h => not_bipartite_all_of_representation a hb h.isBipartite

end IntervalsTuran.OriginalProof.Section2.GeneralPSLAll
