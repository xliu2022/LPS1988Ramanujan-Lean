module
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.JacobiFourSquareIdentity
public import IntervalsTuran.OriginalProof.Section2.GeneralGirthPSLGraph
public import IntervalsTuran.OriginalProof.Section2.PeriodicDivisorLemma

/-! The four-square divisor sum (1.2), generator count, and two checks on the
literal scope of printed statements. -/
@[expose] public section
set_option maxRecDepth 8192
open scoped BigOperators MatrixGroups
namespace IntervalsTuran.LPS1988
open QEC.Coding.TannerLiftedProduct OriginalProof.Section2

/-- Jacobi's four-square theorem in exactly the form used in (1.2). -/
theorem jacobi_four_square_count {n : ℕ} (hn : 0 < n) :
    (lpsQuaternionFullShell n).card = 8 * ∑ d ∈ n.divisors, if 4 ∣ d then 0 else d := by
  rw [← coeff_integerThetaSeries_pow_four_eq_fullShell_card hn,
    integerThetaSeries_pow_four_eq_jacobiFourSquareSeries]
  simp [jacobiFourSquareSeries,hn.ne']

theorem lps_label_count {p : ℕ} (hp : p.Prime) (hp4 : p%4=1) :
    Fintype.card (LPSGeneratorIndex p) = p+1 := by
  change Fintype.card {t // t ∈ lpsQuaternionShell p} = _
  rw [Fintype.card_coe]
  exact card_lpsQuaternionShell_eq_prime_add_one hp hp4

private theorem psl_degree_limit {p : ℕ} (a : GeneralPSLAll.Parameters p) {k : ℕ}
    (h : (GeneralPSLAll.simpleGraph a).IsRegularOfDegree k) :
    k < a.q * (a.q^2-1) / 2 := by
  have hc := (GeneralPSLAll.simpleGraph a).degree_lt_card_verts (1:PSL(2,ZMod a.q))
  rw [h.degree_eq, ← Nat.card_eq_fintype_card] at hc
  refine hc.trans_le (le_of_eq ?_)
  rw [← GeneralPSLAll.cayley_order a]
  exact Nat.card_eq_fintype_card

/-- The actual PSL simple graph has too few vertices for the unrestricted
regularity assertion at the legal pair (61,5). -/
theorem psl_degree_counterexample :
    ∃ a : GeneralPSLAll.Parameters 61, a.q=5 ∧ ¬ (GeneralPSLAll.simpleGraph a).IsRegularOfDegree 62 := by
  let a : GeneralPSLAll.Parameters 61 := ⟨by decide,by decide,5,by decide,by decide,by
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    change legendreSym 5 61=1
    rw [legendreSym.mod]; norm_num⟩
  refine ⟨a,rfl,?_⟩
  intro hd
  have hl := psl_degree_limit a hd
  exact (by decide : ¬ (62 < 5*(5^2-1)/2)) hl

/-- Counterexample to the universal implication in the printed Lemma 4.4. -/
theorem printed_periodic_lemma_false :
    ¬ (∀ G : ℕ → ℂ, Function.Periodic G 5 →
      Filter.Tendsto (fun k : ℕ => divisorCoefficient G (5^k) / (5:ℂ)^k)
        Filter.atTop (nhds 0) → ∀ k : ℕ, divisorCoefficient G (5^k)=0) := by
  intro h
  have hz := h periodFiveExample periodFiveExample_periodic periodFiveExample_normalized_tends_to_zero 0
  rw [periodFiveExample_coefficient] at hz
  exact one_ne_zero hz

end IntervalsTuran.LPS1988
