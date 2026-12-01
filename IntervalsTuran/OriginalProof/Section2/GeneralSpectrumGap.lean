module
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumFinite
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumWeighted
public import IntervalsTuran.OriginalProof.Section2.GeneralSpectrumRepresentation

/-! The two exceptional-eigenvalue conventions in LPS Theorem 4.1. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace IntervalsTuran.OriginalProof.Section2.LabelledHecke
open QEC.Coding.TannerLiftedProduct
open Hecke

variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- An estimate of the genuine theta coefficients, used below at even prime powers. -/
def RepresentationEstimate (p q : ℕ) [Fact q.Prime] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |((PowerSeries.coeff (p^n) (lpsTraceThetaSeries q) : ℕ) : ℝ) -
      GeneralLPS.representationMainTerm p q n| ≤
        C * (((n+1 : ℕ) : ℝ) * (Real.sqrt p)^n)

instance (a : ProjectiveQuotient p G) : Fact a.q.Prime := ⟨a.prime⟩

private abbrev spectrumValues (a : ProjectiveQuotient p G) :=
  (adjacency_symmetric a).eigenvalues (n := Module.finrank ℝ (EuclideanSpace ℝ G)) rfl

private theorem degree_gap (a : ProjectiveQuotient p G) : 2*Real.sqrt p < (p:ℝ)+1 := by
  have hp : (1:ℝ)<p := by exact_mod_cast a.degreePrime.one_lt
  have h₀ := Real.sq_sqrt (le_trans zero_le_one hp.le)
  have hr : 1 < Real.sqrt (p:ℝ) := by nlinarith [Real.sqrt_nonneg (p:ℝ)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]

private theorem outside_exception (a : ProjectiveQuotient p G) (hb : RepresentationEstimate p a.q)
    (E : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ G))))
    (hE : ∀ n : ℕ, (∑ i ∈ E, (polynomial p (2*n)).eval (spectrumValues a i)) =
      (E.card : ℝ) * ∑ k ∈ Finset.range (2*n+1), (p:ℝ)^k)
    (hvol : 2*(Fintype.card G : ℝ) = (E.card:ℝ)*((a.q:ℝ)*((a.q:ℝ)^2-1))) :
    ∀ i ∉ E, |spectrumValues a i| ≤ 2*Real.sqrt p := by
  have hp : (0:ℝ) < p := by exact_mod_cast a.degreePrime.pos
  obtain ⟨C,hC,hb⟩ := hb
  have hq : (1:ℝ) < a.q := by exact_mod_cast a.prime.one_lt
  have hden : (a.q:ℝ)*((a.q:ℝ)^2-1) ≠ 0 := mul_ne_zero (by positivity) (by nlinarith)
  apply abs_le_of_exceptional_trace p hp _ E
  refine ⟨(Fintype.card G:ℝ)/2*C,by positivity,?_⟩
  intro n
  have hs : IsSquare ((p^(2*n):ℕ):ZMod a.q) := by
    refine ⟨(p:ZMod a.q)^n,?_⟩
    rw [Nat.cast_pow,two_mul,pow_add]
  have he := hb (2*n)
  rw [GeneralLPS.representationMainTerm, if_pos hs, pow_mul (Real.sqrt (p:ℝ)),Real.sq_sqrt hp.le] at he
  rw [← trace_polynomial_eq_sum (adjacency a) (adjacency_symmetric a), trace_hecke_eq_theta, hE]
  have alg (r d k x y : ℝ) (h : 2*r = k*d) (hd : d ≠ 0) (hr : 0≤r) :
      |r/2*x-k*y| = r/2 * |x-4*y/d| := by
    have hm : |(r/2)*(x-4*y/d)| = r/2*|x-4*y/d| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤r/2)]
    rw [← hm]; congr 1
    field_simp
    nlinarith [congrArg (fun u : ℝ => u*y) h]
  rw [alg _ _ _ _ _ hvol hden (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

private theorem positive_index (a : ProjectiveQuotient p G) :
    ∃ i, spectrumValues a i = (p:ℝ)+1 := by
  have he := sign_eigenvalue a (1 : G →* ℝ) 1 (fun _ => rfl)
  simp only [Nat.cast_add, Nat.cast_one, mul_one] at he
  exact (adjacency_symmetric a).exists_eigenvalues_eq rfl he

private theorem index_of_eigenvalue (a : ProjectiveQuotient p G) (μ : ℝ)
    (h : Module.End.HasEigenvalue (adjacency a) μ) : ∃ i, spectrumValues a i = μ :=
  (adjacency_symmetric a).exists_eigenvalues_eq rfl h

/-- Multiplicity-one certificate for one distinguished eigenvalue. -/
private theorem multiplicity_one (a : ProjectiveQuotient p G) (μ : ℝ) (i)
    (hi : spectrumValues a i = μ) (hu : ∀ j, spectrumValues a j = μ → j=i) :
    Module.finrank ℝ (Module.End.eigenspace (adjacency a) μ) = 1 := by
  classical
  rw [← (adjacency_symmetric a).card_filter_eigenvalues_eq rfl μ]
  have h : (Finset.univ.filter (fun j => spectrumValues a j = μ)) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu j,fun hj => hj ▸ hi⟩
  exact h ▸ Finset.card_singleton i

theorem residue_spectrum (a : ProjectiveQuotient p G) (hb : RepresentationEstimate p a.q)
    (horder : 2 * (Fintype.card G:ℝ) = (a.q:ℝ)*((a.q:ℝ)^2-1)) :
    (∀ μ : ℝ, Module.End.HasEigenvalue (adjacency a) μ → μ ≠ (p:ℝ)+1 →
      |μ| ≤ 2*Real.sqrt p) ∧
    Module.finrank ℝ (Module.End.eigenspace (adjacency a) ((p:ℝ)+1)) = 1 := by
  classical
  obtain ⟨i,hi⟩ := positive_index a
  have hout := outside_exception a hb {i}
    (by intro n; simp [hi, polynomial,lpsHeckePolynomial_eval_add_one_eq_geomSum])
    (by simpa using horder)
  constructor
  · intro μ hμ hn
    obtain ⟨j,hj⟩ := index_of_eigenvalue a μ hμ
    exact hj ▸ hout j (by simp only [Finset.mem_singleton]; rintro rfl; exact hn (hj.symm.trans hi))
  · apply multiplicity_one a _ i hi
    intro j hj
    by_contra hc
    have h := hout j (by simpa using hc)
    rw [hj, abs_of_nonneg (by positivity)] at h
    exact (not_le.mpr (degree_gap a)) h

/-- The two exceptional eigenvalues are both simple on the nonsquare branch.
The negative one comes from the supplied determinant character. -/
theorem nonresidue_spectrum (a : ProjectiveQuotient p G) (hb : RepresentationEstimate p a.q)
    (horder : (Fintype.card G:ℝ) = (a.q:ℝ)*((a.q:ℝ)^2-1))
    (χ : G →* ℝ) (hχ : ∀ t, χ (a.label t) = -1) :
    (∀ μ : ℝ, Module.End.HasEigenvalue (adjacency a) μ → μ ≠ (p:ℝ)+1 →
      μ ≠ -((p:ℝ)+1) → |μ| ≤ 2*Real.sqrt p) ∧
    Module.finrank ℝ (Module.End.eigenspace (adjacency a) ((p:ℝ)+1)) = 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (adjacency a) (-((p:ℝ)+1))) = 1 := by
  classical
  obtain ⟨i,hi⟩ := positive_index a
  have hem := sign_eigenvalue a χ (-1) hχ
  rw [Nat.cast_add,Nat.cast_one,mul_neg_one] at hem
  obtain ⟨j,hj⟩ := index_of_eigenvalue a _ hem
  have hpos : (0:ℝ) < p+1 := by positivity
  have hij : i ≠ j := by rintro rfl; linarith
  have hout := outside_exception a hb {i,j}
    (by intro n
        simp only [Finset.sum_insert (show i ∉ ({j} : Finset _) by simpa using hij),
          Finset.sum_singleton, hi, hj, eval_even_neg_degree, Finset.card_insert_of_notMem
            (show i ∉ ({j} : Finset _) by simpa using hij), Finset.card_singleton]
        simp [polynomial,lpsHeckePolynomial_eval_add_one_eq_geomSum]; ring)
    (by simp [hij,horder])
  have hu (k) (hk : |spectrumValues a k| = (p:ℝ)+1) : k=i ∨ k=j := by
    by_contra! h
    have h' := hout k (by simp [h.1,h.2])
    rw [hk] at h'
    exact (not_le.mpr (degree_gap a)) h'
  constructor
  · intro μ hμ hp' hm'
    obtain ⟨k,hk⟩ := index_of_eigenvalue a μ hμ
    apply hk ▸ hout k
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact hp' (hk.symm.trans hi)
    · exact hm' (hk.symm.trans hj)
  constructor
  · apply multiplicity_one a _ i hi
    intro k hk
    rcases hu k (by rw [hk,abs_of_pos hpos]) with e|rfl
    · exact e
    · linarith
  · apply multiplicity_one a _ j hj
    intro k hk
    rcases hu k (by rw [hk,abs_neg,abs_of_pos hpos]) with rfl|e
    · linarith
    · exact e

end IntervalsTuran.OriginalProof.Section2.LabelledHecke
